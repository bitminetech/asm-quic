import Proofs.QuicHkdfExtractARM64Start
import Expected.QuicHkdfExtractARM64Outcome
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)


theorem Run.keeps {xs} (run : Run base s xs t) : Retained s.mem t.mem := by
  have eq : evalSvc noSyscalls = noSyscalls := by
    funext st
    simp [evalSvc,noSyscalls,State.setStatus]
  induction run with
  | nil => exact keep _
  | @step p i s out rest _ _ _ _ _ _ ih =>
    have one := Quic.TPWrite.ARM64.Access.instruction s i
    rw [eq] at one
    exact one.trans ih

theorem preserve (e : Entry os base s) (h : Linked os base s t)
    (eff : ChildEffect (bottom s) (reg s 2) t u (saltArg s) (ikmArg s))
    (rights : Retained t.mem u.mem) : Stable s u.mem := by
  refine ⟨h.fixed.stable.keep.trans rights,?_⟩
  intro p hp
  refine Eq.trans (eff.frame p ?_ ?_ ?_) (h.fixed.stable.frame p hp)
  · rw [within,e.low]
    have := e.room
    rcases hp with off | spill
    · have := off.1
      unfold stackFree at this
      omega
    · omega
  · rw [within,e.stack.index (by decide),e.low]
    have := e.room
    rcases hp with off | spill
    · have := off.1
      unfold stackFree at this
      omega
    · omega
  · rcases hp with off | spill
    · exact off.2
    · apply e.buffers.apart
      rw [within,e.low]
      have := e.room
      omega

def popLog (base : Address) (s : State) : List Event :=
  [⟨base+388,4,[]⟩] ++ restoreLog base (stack s)

theorem ended (e : Entry os base s) (h : Linked os base s t)
    (eff : ChildEffect (bottom s) (reg s 2) t u (saltArg s) (ikmArg s))
    (rights : Retained t.mem u.mem) :
    ∃ out, Path (win os) base u (popLog base s) out ∧ Exit s out := by
  have stable := preserve e h eff rights
  have pc := eff.pc.trans h.link
  have p := one (s:=u) (k:=97) (stable.code e) (by decide) pc eff.live (dec97 (win os)) (op97_eq _ _)
  have frame : Written base s (op97 u) := by
    refine ⟨?_,eff.live,?_,stable⟩
    · change u.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change u.sp+272 = _
      rw [eff.sp]
      change spot s 816 + 272 = _
      rw [← workSpot]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = u.mem at mem
  refine ⟨out,p.trans restore,sp,link,live,status.trans eff.status,saved,?_⟩
  rw [mem]
  refine ⟨eff.result,?_⟩
  intro a away dst
  have off := e.off.mpr away
  have eq := stable.clearRead e (show free s a from ⟨off,dst⟩)
  simp only [Memory.read8,eq]

end Quic.HkdfExtract.ARM64
