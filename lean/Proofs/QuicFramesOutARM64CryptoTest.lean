import Proofs.QuicFramesOutARM64CryptoSites
import Proofs.QuicFramesOutCryptoWords

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}

theorem Live.cryptoData {i : Nat} (e : Loaded l a) (h : Live a s i q) :
    CryptoWords a.b (s.mem.read64) q := by
  obtain ⟨_,m,bank,dv⟩ := h
  exact dv.cryptoWords e.geometry e.fields (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) bank (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)

theorem Live.advance {i j : Nat} {t : Arm64.State} (h : Live a s i q) (mem : t.mem = s.mem)
    (active : Active a t j q.app.wire.length) : Live a t j q := by
  obtain ⟨_,m,bank,dv⟩ := h
  refine ⟨active,m,?_,dv⟩
  rw [mem]
  exact bank

def cryptoTestLog (b : Buffers) : List Event :=
  [⟨b.entry+564,4,[(.read,b.sprec+384,8)]⟩,
   ⟨b.entry+568,4,[(.read,b.sprec+376,8)]⟩,
   ⟨b.entry+572,4,[]⟩,
   ⟨b.entry+576,4,[]⟩]

theorem cryptoTestScope (e : Loaded l a) : Scoped os.profile a.b (cryptoTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 564)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads os.profile a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads os.profile a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoTest (e : Loaded l a) (start : Live a s 564 q) :
    ∃ t, Path engine os.profile a.b (cryptoTestLog a.b) s t ∧
      Live a t (if a.b.cryptoSize ≤ q.sent.toNat then 952 else 580) q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have p0 : s.pc = a.b.entry+564 := h.pc
  let u1 := inst564 s
  have r0 := at_inst564 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26+384) 8;rw [h.sprec];exact .inl (g.spaceRead (i := 384) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+564,4,[(.read,reg s 26+384,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry+568 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst568 u1
  have r1 := at_inst568 (s := u1) e h.frame h.live p1 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26+376) 8;rw [h.sprec];exact .inl (g.spaceRead (i := 376) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+568,4,[(.read,reg s 26+376,8)]⟩] u1 u2 at r1
  rw [h.sprec] at r1
  have p2 : u2.pc = a.b.entry+572 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst572 u2
  have r2 := at_inst572 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+572,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+576 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst576 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+576,4,[]⟩] u3 (inst576 u3) at r3
  have run : Path engine os.profile a.b (cryptoTestLog a.b) s (inst576 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have cond : ConditionHolds .CS u3.pstate = decide (a.b.cryptoSize ≤ q.sent.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (s.mem.read64 (reg s 26+384)) (~~~(s.mem.read64 (reg s 26+376))) true).2 = _
    rw [unsignedCarry,h.sprec,data.sent,data.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cryptoSmall a.b)]
    rfl
  rw [inst576,cond] at run
  by_cases empty : a.b.cryptoSize ≤ q.sent.toNat
  · have target : u3.pc+376 = a.b.entry+952 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos empty,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,start.2⟩⟩
  · have target : u3.pc+4 = a.b.entry+580 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg empty,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,start.2⟩⟩

end Quic.FramesOut.ARM64
