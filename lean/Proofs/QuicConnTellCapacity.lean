import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellSelection
import Proofs.QuicConnTellNotice

namespace Quic.ConnTell.Registered

variable {p b m xs tx} {q : Request} {c : Cursor}

theorem Inputs.ready (input : Inputs b m xs tx) (g : Geometry p b) (j : NoticeSite)
    (rq : readRequest b m = q) (st : readCursor b m = c)
    (fit : j.size ≤ room q c) : ListReady b m c.count j.size := by
  subst q c
  have d := (Installed.start p b m).roomData g input
  refine ⟨?_,input.valid.aligned,by cases j <;> decide,by cases j <;> decide,d.size,d.offset,d.count⟩
  unfold room Room.available at fit
  rw [d.extent] at fit
  have h := d.packed
  have step : 0 < j.size := by cases j <;> decide
  omega

end Quic.ConnTell.Registered
