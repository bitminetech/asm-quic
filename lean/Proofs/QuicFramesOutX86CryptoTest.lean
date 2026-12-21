import Proofs.QuicFramesOutX86CryptoSites
import Proofs.QuicFramesOutCryptoWords

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}

theorem Live.cryptoData {i : Nat} (e : Loaded l a) (h : Live a s i q) :
    CryptoWords a.b (s.mem.readSize .q) q := by
  obtain ⟨_,m,bank,dv⟩ := h
  exact dv.cryptoWords e.geometry e.fields (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit) bank (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)

theorem Live.advance {i j : Nat} {t : Cpu} (h : Live a s i q) (mem : t.mem = s.mem)
    (active : Active a t j q.app.wire.length) : Live a t j q := by
  obtain ⟨_,m,bank,dv⟩ := h
  refine ⟨active,m,?_,dv⟩
  rw [mem]
  exact bank

def cryptoTestLog (b : Buffers) : List Event :=
  [⟨b.entry+608,7,[(.read,b.sprec+384,8)]⟩,
   ⟨b.entry+615,7,[(.read,b.sprec+376,8)]⟩,
   ⟨b.entry+622,6,[]⟩]

theorem cryptoTestScope (e : Loaded l a) : Scoped os.profile a.b (cryptoTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads os.profile a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 615)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads os.profile a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 622)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoTest (e : Loaded l a) (start : Live a s 608 q) :
    ∃ t, Path engine os.profile a.b (cryptoTestLog a.b) s t ∧
      Live a t (if a.b.cryptoSize ≤ q.sent.toNat then 1029 else 628) q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have p0 : s.rip = a.b.entry+608 := h.pc
  let u1 := inst608 s
  have r0 := at_inst608 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.r14+384,8)]⟩] s u1 at r0
  rw [p0,h.sprec] at r0
  have p1 : u1.rip = a.b.entry+615 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst615 u1
  have r1 := at_inst615 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.r14+376,8)]⟩] u1 u2 at r1
  rw [p1,h.sprec] at r1
  have p2 : u2.rip = a.b.entry+622 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst622 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst622 u2) at r2
  rw [p2] at r2
  have run : Path engine os.profile a.b (cryptoTestLog a.b) s (inst622 u2) :=
    r0.append (r1.append (r2))
  have cond : Cc.ae.eval u2.flags = decide (a.b.cryptoSize ≤ q.sent.toNat) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.r14+384)) (s.mem.readSize .q (s.regs.r14+376)) s.flags) = _
    rw [unsignedCarry,h.sprec,data.sent,data.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cryptoSmall a.b)]
    rfl
  rw [inst622,cond] at run
  by_cases empty : a.b.cryptoSize ≤ q.sent.toNat
  · have target : u2.rip+6+401 = a.b.entry+1029 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1029) = true := (e.executable _ (g.site (d := 1029) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos empty,target,Cpu.setRipChecked,if_pos canon] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,start.2⟩⟩
  · have target : u2.rip+6 = a.b.entry+628 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg empty,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,start.2⟩⟩

end Quic.FramesOut.X86_64
