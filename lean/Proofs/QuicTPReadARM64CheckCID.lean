import Proofs.QuicTPReadARM64ZeroCID
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}

def checkCIDLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1060,4,[(.read,cell p b 152,8)]⟩,
   ⟨b.entry+1064,4,[]⟩]

theorem checkCIDScope (e : Loaded l a) : Scoped os.profile a.b (checkCIDLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1060)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8))
      (show reads os.profile a.b (cell os.profile a.b 152) 8 from
        .inr (.inr (g.frameRead (d := 152) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1064)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCID (e : Loaded l a) (c : Children Arm64.State)
    (back : CIDBack a s 1060 cur last wire q yes) :
    ∃ t, Route engine os.profile a.b c ((checkCIDLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if yes then 1068 else 1204) cur wire q ∧
      reg t 26 = last := by
  have h := back.loop
  have p0 : s.pc = a.b.entry + 1060 := h.pc
  have addr : s.sp+152 = cell os.profile a.b 152 := by rw [h.sp];rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact e.geometry.fp_aligned)
  have lo : s.mem.canRead (s.sp+152) 8 = true := by
    rw [addr]
    exact Framed.read e h.frame _ _ (.inr (.inr
      (e.geometry.frameRead (d := 152) (by cases os <;> decide) (by decide))))
  let u := clearOp4 s
  have pc : u.pc = a.b.entry+1064 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have steps := (clearOpStep4 e h.frame h.live p0 al lo).append
    (clearOpStep5 (s := u) e h.frame h.live pc)
  have path : Path engine os.profile a.b (checkCIDLog os.profile a.b) s (clearOp5 u) := by
    simpa [observe,h.sp,cell,checkCIDLog] using steps
  have run := Route.block (c := c) path (checkCIDScope e)
  have zero : reg u 0 = 0 ↔ yes = false := by
    change s.mem.read64 (s.sp+152) = 0 ↔ _
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 152) (by cases os <;> decide)),back.result]
    cases yes <;> decide
  simp only [clearOp5,zero,pc,BitVec.add_assoc] at run
  cases yes
  · rw [if_pos rfl] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,back.finish⟩
  · rw [if_neg (by decide)] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,back.finish⟩

end Quic.TPRead.ARM64
