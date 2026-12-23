import Proofs.QuicHpCoreARM64Equal
import Proofs.QuicHpCoreARM64Commit

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Crypto.Baseline (BorrowScope)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {base : Address} {s t u : State} {scope : BorrowScope}

def Preserving (os : OS) (base : Address) (s : State) (tr : Trace) :=
  ∃ u, RunTo os base s u tr ∧ Quic.TPWrite.ARM64.Access.Retained s.mem u.mem ∧
    ∀ a, free s a → u.mem.cells a = s.mem.cells a

theorem completePreserving (e : Entry os base s) (pre : Path (win os) base s (launchLog base s) t)
    (run : ScopedReturn (childPC os base) scope t u (wrapperSuccessEvents t))
    (len : (wrapperSuccessEvents t).length ≤ wrapperSuccessBudget 16) (back : Resumed base s u) :
    Preserving os base s (transcript base s (wrapperSuccessEvents t)) := by
  obtain ⟨v,store,h,rv,bytes⟩ := commit e back
  obtain ⟨out,restore,mem,sp,pc,live,status,nv⟩ := restorePath e h
  refine ⟨out,⟨⟨t,u,pre,rfl,run.run,Nat.le_trans len budget,store.trans restore,rfl⟩,
    live,pc,sp,nv,status.trans rv,?_⟩,by rw [mem]; exact h.stable.keep,by rw [mem]; exact fun _ => h.stable.clearRead e⟩
  rw [mem]
  exact ⟨bytes,fun _ sep off => read8_of_cell _ (h.stable.clearRead e ⟨e.off.mpr sep,off⟩)⟩

theorem preserving (os : OS) (base : Address) :
    ∀ (s t : State) (l r : BorrowScope), Entry os base s ∧ Grants os base s l →
    Entry os base t ∧ Grants os base t r → Public s t →
    ∃ trace, Preserving os base s trace ∧ Preserving os base t trace := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,k⟩ := et
  obtain ⟨a,pa,h⟩ := launch e
  obtain ⟨b,pb,j⟩ := launch f
  obtain ⟨u,runA,lenA,postA⟩ := h.invoke e g
  obtain ⟨v,runB,lenB,postB⟩ := j.invoke f k
  have same := (h.ready e g).public (j.ready f k) (h.public j pub)
  have left := completePreserving e pa runA lenA postA
  rw [sameTrace base pub same] at left
  exact ⟨_,left,completePreserving f pb runB lenB postB⟩

#print axioms preserving

end Quic.HpCore.ARM64
