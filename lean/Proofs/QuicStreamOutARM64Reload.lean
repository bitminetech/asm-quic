import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64MarkFin

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n i : Nat}

structure Billing (a : Invocation os) (s : Arm64.State) (i : Nat)
    (q : Quic.StreamOut.State) (job : Transfer) (n : Nat) : Prop where
  active : Active a s i q.wire.length
  snapshot : ∃ m, Installed os.profile a.b m (bytes s.mem)
    ([(bodyStart os.profile+16,BitVec.ofNat 64 job.count),
      (bodyStart os.profile+8,finWord job.fin),(bodyStart os.profile+0,BitVec.ofNat 64 job.offset)] ++ dataSlots a) ∧
    DataView os.profile a.b (bytes a.initial.mem) m q
  actual : reg s 0 = BitVec.ofNat 64 n
  flag : reg s 1 = finWord job.fin
  count : reg s 2 = BitVec.ofNat 64 job.count

theorem Billing.view (src : Billing a s i q job n) : DataAt a s i q := by
  obtain ⟨m,bank,data⟩ := src.snapshot
  exact ⟨src.active,m,bank.drop.drop.drop,data⟩

def reloadLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1164,4,[(.read,localPtr p b 8,16)]⟩]

theorem reloadScope (e : Loaded l a) : Scoped os.profile a.b (reloadLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1164)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 8,16)) (show reads os.profile a.b (localPtr os.profile a.b 8) 16 from .inr (.inr (.inr (g.localInside (off := 8) (n := 16) (by decide) (by decide))))))) ?_
  exact .empty



theorem reload (e : Loaded l a) (src : Returned a q job .fresh ans s)
    (ok : reply ans = .sent) :
    ∃ t, Path engine os.profile a.b (reloadLog os.profile a.b) s t ∧
      Billing a t 1168 (afterFrame a.b q job ans) job ans.report.1 := by
  have h := src.active
  rw [responsePC,if_pos ok,rejoinPC] at h
  have bank := src.saved.drop.drop.drop.drop.drop
  have g := e.geometry
  have flag : wordAt (bytes s.mem) (localPtr os.profile a.b 8) = finWord job.fin :=
    bank.drop.value _ _ List.mem_cons_self
  have count : wordAt (bytes s.mem) (localPtr os.profile a.b 16) = BitVec.ofNat 64 job.count :=
    bank.value _ _ List.mem_cons_self
  have p0 : s.pc = a.b.entry + 1164 := h.pc
  have loc : s.sp+8 = localPtr os.profile a.b 8 := by rw [h.sp];cases os <;> rfl
  have high : s.sp+8+8 = localPtr os.profile a.b 16 := by
    rw [h.sp,BitVec.add_assoc];cases os <;> rfl
  have lo : s.mem.read64 (s.sp+8) = finWord job.fin := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (g.reportValid (d := 8) (by decide))]
    exact flag
  have hi : s.mem.read64 (s.sp+8+8) = BitVec.ofNat 64 job.count := by
    rw [high,Quic.TPWrite.ARM64.read_word _ _ (g.reportValid (d := 16) (by decide))]
    exact count
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst1164 s
  have r0 := at_inst1164 e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc];exact g.reportRead (by decide)))
    (h.frame.read e _ _ (by rw [high];exact g.reportRead (by decide)))
  change Path engine os.profile a.b [⟨a.b.entry+1164,4,[(.read,s.sp+8,16)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry + 1168 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,⟨_,bank,src.data⟩,src.count ok,lo,hi⟩

end Quic.StreamOut.ARM64
