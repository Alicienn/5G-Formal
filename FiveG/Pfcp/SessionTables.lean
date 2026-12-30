import FiveG.Pfcp.SessionTablesA
import FiveG.Pfcp.SessionTablesB
import FiveG.Pfcp.SessionTablesC
import FiveG.Pfcp.SessionTablesD
import FiveG.Pfcp.SessionTablesH

/-! All the tables of PFCP: those of the node related messages (`NodeTables.lean`) and those of the session related messages (29.244 7.5), each in its file. -/
namespace FiveG.Pfcp

/-- The rows of each table. A container has rows in one of these functions only. -/
def Container.rows (c : Container) : List ElementRow := c.nodeRows ++ c.establishmentRows ++ c.detectionRows ++ c.forwardingRows ++ c.ruleRows ++ c.establishedRows ++ c.modificationRows ++ c.updateRows ++ c.reportRows

end FiveG.Pfcp
