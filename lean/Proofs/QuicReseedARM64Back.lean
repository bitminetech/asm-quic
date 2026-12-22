import Proofs.QuicMessageHashARM64Data
import Expected.QuicReseedARM64Outcome
import Proofs.QuicReseedARM64Setup
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Quic.MessageHash.ARM64 (extractRead shaKeeps)
open Quic.TPWrite.ARM64.Access (Retained)
variable {obs : List Crypto.ARM64.Imported.InstructionObservation}

theorem replay {log} (h : ObservedReplay (program a) s log t) :
    ObservedReplay (wrapper base delta) s log t := by
  induction h with
  | done => exact .done _
  | @step s t u event trace one rest ih =>
    cases one with
    | exec live fetched seen => exact .step (.exec live fetched seen) ih

theorem le (m : Memory) : LittleEndian m.read64 m.read8 := extractRead m

theorem updated (h : Entered s t base delta) (result : ShaReturn t u) :
    Updated s.mem.read8 u.mem.read8 (key s) (entropy s) := by
  have out := result.2.2.2.2.1
  rw [h.arg,h.dst,h.packed.headers.2.2] at out
  unfold Updated update
  rw [← h.packed.payload (le _) (le _)]
  apply List.ext_getElem
  · simp [collect]
  intro i hi hj
  have bound : i < 32 := by simpa [collect] using hi
  have same := out i bound
  rw [getElem!_pos _ _ (by simpa [digest] using bound)] at same
  simpa [collect,offset,digest,bytes] using same

structure Back (s u : State) (base : Address) : Prop where
  pc : u.pc = base+100
  live : u.status = .Running
  sp : u.sp = block s
  rights : Retained s.mem u.mem
  outside : ∀ p, free s p → separate s p → u.mem.cells p = s.mem.cells p
  slots : ∀ i < 96, u.mem.cells (offset (saved s) i) = (savedMemory s (saved s) 6).cells (offset (saved s) i)
  effect : Updated s.mem.read8 u.mem.read8 (key s) (entropy s)

theorem resumed (e : Entry base delta s) (h : Entered s t base delta)
    (run : HashRun (shaPC base delta) t obs u) : Back s u base := by
  obtain ⟨_,exec,_,_,result⟩ := run
  have frame := result.2.2.2.2.2.2.2.1
  rw [h.sp,h.dst] at frame
  have lo := e.room
  refine ⟨result.1.trans h.lr,result.2.2.1,result.2.1.trans h.sp,
    h.data.rights.trans (shaKeeps exec),?_,?_,updated h result⟩
  · intro p outside apart
    refine Eq.trans (frame _ apart ?_) (h.data.away e outside)
    rw [blockNat e]
    unfold free at outside;omega
  · intro i hi
    have addr := savedSlot e hi
    have sep : separate s (offset (saved s) i) := by
      unfold separate
      by_cases lt : (offset (saved s) i).toNat < (key s).toNat
      · exact .inl lt
      right
      apply Classical.byContradiction
      intro hit
      have busy := keyFree e (a:=offset (saved s) i) (by unfold Native.inside;omega)
      unfold free at busy;omega
    refine Eq.trans (frame _ sep ?_) (h.data.frame _ ?_)
    · rw [blockNat e];omega
    · intro j hj eq
      have low := blockSlot e (show j < 96 by omega)
      rw [← eq] at low
      omega

end Quic.Reseed.ARM64
