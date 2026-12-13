#[derive(Debug, Clone)]
#[expect(dead_code, reason = "diagnostic fields inspected via Debug")]
pub(crate) enum CoreError {
    AdtError(String),
}

pub(crate) type CoreResult<T> = Result<T, CoreError>;
