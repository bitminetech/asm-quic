import Proofs.QuicTPWriteARM64Access
import Expected.QuicMessageHashARM64Invoke
import Proofs.QuicMessageHashARM64Child
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


open Crypto.ARM64.Imported (InstructionObservation)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPWrite.ARM64.Access (Retained instruction keep)

theorem toOutput {pre body post} (h : Native.Run base delta s pre body post) :
    ∃ out, RunTo base delta s out pre body post := by
  obtain ⟨t,h⟩ := h
  exact ⟨_,t,rfl,h⟩

theorem Path.keeps {log} (h : Path base s log t) : Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @next k i s t tail _ _ _ _ _ ih =>
    exact MemoryFrame.trans (instruction s i) ih

theorem callerKeeps {log} (h : ObservedReplay (Quic.TlsHash.ARM64.program base) s log t) :
    Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @step s t u event trace one rest ih =>
    cases one with
    | @exec i _ _ _ => exact MemoryFrame.trans (instruction s i) ih

theorem shaKeeps {log} (h : Native.Fetched base s log t) : Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @next s t i tail _ _ _ ih => exact MemoryFrame.trans (instruction s i) ih

theorem runKeeps {pre body post} (h : RunTo base delta s t pre body post) :
    Retained s.mem t.mem := by
  obtain ⟨v,rfl,before,_,_,mid,_,_,last,_⟩ := h
  exact (callerKeeps before).trans ((shaKeeps mid).trans (callerKeeps last))

theorem writable {m n : Memory} (r : Retained m n) (a : Address) (k : Nat) :
    n.canWrite a k = m.canWrite a k := by
  change n.allPerm _ a k = m.allPerm _ a k
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Memory.allPerm,r.perm,ih]

#print axioms runKeeps
end Quic.MessageHash.ARM64
