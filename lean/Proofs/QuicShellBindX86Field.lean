import Proofs.QuicShellBindField
import Proofs.QuicShellCloseX86Memory
import Proofs.QuicShellBindX86Provider

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellClose.X86_64 (half halves halfWrite halfFrame)
open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {v : Word}

def readView (m : Mem) : Reader :=
  ⟨fun x => some (m.readSize .q x),m.read⟩

def atSlot (p : Key) (n : Nat) (x : Word) :=
  ∃ b < 8, x = plus p.list (8*n) + BitVec.ofNat 64 b

structure Recorded (os : OS) (p : Key) (s : Cpu) (m z : Mem) (n : Nat) (v : Word) : Prop where
  broad : Frame os p s.mem z
  stored : Stored os p s z
  field : FieldWrite p (readView m) (readView z) n v

theorem record (g : Geometry .bind (profile os) p) (h : Stable os p s t)
    (hn : n < 5) (fr : MemoryFrame (atSlot p n) t.mem z)
    (hit : z.readSize .q (plus p.list (8*n)) = v) :
    Recorded os p s t.mem z n v := by
  have f : MemoryFrame p.part.Contains t.mem z := by
    refine MemoryFrame.weaken fr ?_
    rintro _ ⟨b,hb,rfl⟩
    exact offset_in g.part (reportRoom g hn) hb
  refine ⟨MemoryFrame.trans h.broad (MemoryFrame.weaken f (fun _ h => .inr (.inl h))),
    ?_,⟨?_,congrArg some hit,?_⟩⟩
  · intro j hj
    refine (MemoryFrame.read64 f _ ?_).trans (h.stored j hj)
    exact fun _ ha bad => (g.listApart _ bad).1 (.inl (offset_in g.stackValid (cellRoom g hj) ha))
  · exact fun x hx => f x (fun hit => (g.listApart _ hit).2.2.2 hx)
  intro j hj neq
  refine congrArg some (MemoryFrame.read64 fr _ ?_)
  rintro a ha ⟨b,hb,same⟩
  unfold plus at same
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
  have bad := congrArg (fun v : Address => (v-p.list).toNat) same
  simp only [BitVec.add_comm p.list,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at bad
  omega

theorem recordWord (g : Geometry .bind (profile os) p) (h : Stable os p s t)
    (hn : n < 5) {a x : Word} (address : a = plus p.list (8*n)) (value : x = v) :
    Recorded os p s t.mem (t.mem.writeSize .q a x) n v := by
  subst a x
  exact record g h hn (MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩))
    (Quic.DerIntGet.X86_64.readWordWrite _ _ _)

theorem halfAfterZero (m : Mem) (a v : Word)
    (zero : m.readSize .q a = 0) :
    (m.writeSize .d a v).readSize .q a = (v.setWidth 32).zeroExtend 64 := by
  let u := m.writeSize .d a v
  have low : (u.readSize .q a).setWidth 32 = v.setWidth 32 :=
    (halves u a).1.trans (halfWrite _ _ _)
  have fr : MemoryFrame (fun x => ∃ b < 4, x = a + BitVec.ofNat 64 b) m u :=
    halfFrame _ _ _ (fun b hb => ⟨b,hb,rfl⟩)
  have other : half u (a+4) = half m (a+4) := by
    apply congrArg (fun w : Word => w.setWidth 32)
    apply MemoryFrame.readN fr
    rintro i hi ⟨b,hb,eq⟩
    change a + BitVec.ofNat 64 4 + BitVec.ofNat 64 i = _ at eq
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    have bad := congrArg (fun x : Word => (x-a).toNat) eq
    simp only [BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at bad
    omega
  have hi := (halves u a).2.trans (other.trans (halves m a).2.symm)
  rw [zero] at hi
  change (u.readSize .q a >>> 32).setWidth 32 = 0#32 at hi
  apply BitVec.eq_of_toNat_eq
  change (u.readSize .q a).toNat = _
  have lim := (u.readSize .q a).isLt
  have bottom := congrArg BitVec.toNat low
  have top := congrArg BitVec.toNat hi
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    BitVec.toNat_zero,Nat.shiftRight_eq_div_pow] at bottom top ⊢
  omega

theorem recordLow (g : Geometry .bind (profile os) p) (h : Stable os p s t)
    (hn : n < 5) {a : Word} (address : a = plus p.list (8*n))
    (zero : t.mem.readSize .q a = 0) (v : Word) :
    Recorded os p s t.mem (t.mem.writeSize .d a v) n ((v.setWidth 32).zeroExtend 64) := by
  subst a
  exact record g h hn (halfFrame _ _ _ (fun b hb => ⟨b,by omega,rfl⟩))
    (halfAfterZero _ _ _ zero)

end Quic.ShellUDP.Bind.X86_64.BindProof
