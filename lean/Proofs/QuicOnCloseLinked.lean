import Expected.QuicOnCloseImages
import Reference.QuicOnClose

namespace Quic.OnClose
open Quic.Put24.Contract (Profile)
open Quic.Slot (Word)
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

theorem Linked.registered (p : Profile) : Linked.Registered p := by
  refine ⟨?_,?_,?_,?_⟩
  · cases p <;> decide +kernel
  · cases p <;> exact .tail _ (.head _)
  · cases p <;> decide +kernel
  · cases p <;> exact .tail _ (.tail _ (.tail _ (.head _)))

theorem expired (v : Fields) (code now : Word) (h : 3 ≤ v.state.toNat) :
    request v code now = none := by
  simp [request,ConnClose.reference,h]

theorem active (v : Fields) (code now : Word) (h : v.state.toNat < 3) :
    request v code now = some ⟨3,(v.flags ||| 1024) ||| 516,code,
      if v.reason = 0 then some 1 else none,
      (CloseTimer.reference now v.smooth v.variance v.delay).2⟩ := by
  simp [request,ConnClose.reference,Nat.not_le.mpr h]

end Quic.OnClose
