//! The CU baseline format of `cu/<name>.txt`: one `scenario cu` line per
//! scenario, sorted by name, blank lines ignored. `tests/cu.rs` writes and
//! checks the files; xtask (`cu-check`, `cu-diff`) compares them across
//! revisions. Both go through this module.

/// `(scenario, cu)` rows in file order. Fails on a line that is not exactly a
/// name and a `u64`, and on a repeated name.
pub fn parse(text: &str) -> Result<Vec<(String, u64)>, String> {
    let mut rows: Vec<(String, u64)> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let bad = || format!("line {}: bad baseline line {line:?}", i + 1);
        let mut fields = line.split_whitespace();
        let (Some(name), Some(cu), None) = (fields.next(), fields.next(), fields.next()) else {
            return Err(bad());
        };
        let cu = cu.parse().map_err(|_| bad())?;
        if rows.iter().any(|(n, _)| n == name) {
            return Err(format!("line {}: duplicate scenario {name:?}", i + 1));
        }
        rows.push((name.to_string(), cu));
    }
    Ok(rows)
}

/// The file contents for `rows` (expected sorted by name).
pub fn render(rows: &[(String, u64)]) -> String {
    rows.iter().map(|(n, cu)| format!("{n} {cu}\n")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let rows = vec![("a".to_string(), 1), ("b_2".to_string(), 120)];
        assert_eq!(render(&rows), "a 1\nb_2 120\n");
        assert_eq!(parse(&render(&rows)).unwrap(), rows);
    }

    #[test]
    fn blank_lines_ignored() {
        assert_eq!(parse("\na 1\n\n").unwrap(), vec![("a".to_string(), 1)]);
    }

    #[test]
    fn malformed_lines_fail() {
        for text in ["a", "a b", "a 1 2", "a -1", "a 1\na 2"] {
            assert!(parse(text).is_err(), "{text:?}");
        }
    }
}
