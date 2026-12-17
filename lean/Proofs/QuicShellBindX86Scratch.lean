import Proofs.QuicShellBindX86Family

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

open Quic.ShellSockaddr (Within)
open Quic.ShellBind (Report)
open Quic.ShellClose.X86_64 (halfWrite halfFrame half)
variable {r : Report} {d : Option Word} {loc : Nat}

variable {a : Profile}

theorem frameOffset (g : Geometry .bind a p) {d : Nat} (fit : d < frameSize .bind a) :
    (plus (p.frame .bind a) d).toNat = (p.frame .bind a).toNat + d := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame .bind a) (frameSize .bind a)).Valid := by
    change (p.frame .bind a).toNat + frameSize .bind a ≤ 2^64
    omega
  exact offset_nat valid (d := d) (w := 1) fit (by decide)

structure Scratch (os : OS) (off size : Nat) : Prop where
  fit : off+size ≤ frameSize .bind (profile os)
  available : off+size ≤ frameSize .bind (profile os)-48

theorem scratchSafe (g : Geometry .bind (profile os) p)
    (fit : Scratch os off n) (x : Address)
    (hit : Within (plus (p.frame .bind (profile os)) off) n x) : transient os p x := by
  obtain ⟨i,hi,rfl⟩ := hit
  have bound := fit.fit
  have h := fit.available
  refine ⟨offset_in g.stackValid (g.room off n bound (by omega)) hi,?_⟩
  rw [show plus (p.frame .bind (profile os)) off + BitVec.ofNat 64 i =
      plus (p.frame .bind (profile os)) (off+i) by simp [plus,BitVec.ofNat_add,BitVec.add_assoc],
    frameOffset g (by omega)]
  omega

theorem Positioned.stack (g : Geometry .bind (profile os) p)
    (h : Positioned os p s t loc r d) (fr : MemoryFrame (transient os p) t.mem z) :
    Frame os p s.mem z ∧ Stored os p s z ∧ Draft p (readView s.mem) (readView z) r := by
  have stack : Before os p t.mem z := MemoryFrame.weaken fr (fun _ hit => hit.1)
  let v := {t with mem := z}
  exact ⟨MemoryFrame.trans h.broad (MemoryFrame.weaken stack (fun _ => Or.inl)),
    h.stored.extend g fr,Draft.stack (u := v) g h.draft stack⟩

def intAt (m : Mem) (a : Address) := m.readSize .d a

theorem intOutside {allowed : Address → Prop} (fr : MemoryFrame allowed m z) (a : Address)
    (outside : ∀ i < 4, ¬ allowed (a + BitVec.ofNat 64 i)) : intAt z a = intAt m a := by
  exact MemoryFrame.readN fr a 4 outside

theorem intValue1 (m : Mem) (a : Word) :
    (m.writeSize .d a 1).readSize .d a = 1 := by
  have diff (i j : Word) (h : i ≠ j) : (a+i == a+j) = false := by
    simp [h]
  have d (i : Word) (h : i ≠ 0) : (a+i == a) = false := by simp;exact h
  simp [Mem.readSize,Mem.writeSize,Size.bytes,Mem.readN,Mem.writeN,Mem.read,Mem.write,
    BitVec.add_assoc,diff,d]
  <;> rfl

theorem intValue32 (m : Mem) (a : Word) :
    (m.writeSize .d a 32).readSize .d a = 32 := by
  have diff (i j : Word) (h : i ≠ j) : (a+i == a+j) = false := by
    simp [h]
  have d (i : Word) (h : i ≠ 0) : (a+i == a) = false := by simp;exact h
  simp [Mem.readSize,Mem.writeSize,Size.bytes,Mem.readN,Mem.writeN,Mem.read,Mem.write,
    BitVec.add_assoc,diff,d]
  <;> rfl

theorem intValue4194304 (m : Mem) (a : Word) :
    (m.writeSize .d a 4194304).readSize .d a = 4194304 := by
  have diff (i j : Word) (h : i ≠ j) : (a+i == a+j) = false := by
    simp [h]
  have d (i : Word) (h : i ≠ 0) : (a+i == a) = false := by simp;exact h
  simp [Mem.readSize,Mem.writeSize,Size.bytes,Mem.readN,Mem.writeN,Mem.read,Mem.write,
    BitVec.add_assoc,diff,d]
  <;> rfl


theorem intFrame (g : Geometry .bind (profile os) p)
    (fit : Scratch os off 4) (m : Mem) (v : Word) :
    MemoryFrame (transient os p) m
      (m.writeSize .d (plus (p.frame .bind (profile os)) off) v) :=
  halfFrame _ _ _ (fun j hj => scratchSafe g fit _ ⟨j,hj,rfl⟩)

theorem optAfter (g : Geometry .bind (profile os) p) {q : Query}
    (plain : Plain q) (reply : Reply os p env q t u) :
    intAt u.mem (optPtr (profile os) p) = intAt t.mem (optPtr (profile os) p) := by
  have fr : MemoryFrame (area os p) t.mem u.mem := by
    exact fun x no => reply.outside x (fun hit => hit.elim no (plain.noWrites _ _ _))
  apply intOutside fr
  intro i hi hit
  have bad := hit.2.2
  change (plus (p.frame .bind (profile os)) (optOffset (profile os)) + BitVec.ofNat 64 i).toNat < _ at bad
  rw [show plus (p.frame .bind (profile os)) (optOffset (profile os)) + BitVec.ofNat 64 i =
      plus (p.frame .bind (profile os)) (optOffset (profile os)+i) by
      simp [plus,BitVec.ofNat_add,BitVec.add_assoc],frameOffset g ?_] at bad
  all_goals
    cases os <;> simp only [profile,Quic.ShellAddress.X86_64.profile,frameSize,image,optOffset,
      addrOffset,reduceCtorEq,if_true,if_false] at bad ⊢ <;> omega

theorem intReturn (g : Geometry .bind (profile os) p)
    (fr : MemoryFrame (returnCell os p) m z) (i : Nat) (fit : i+4 ≤ frameSize .bind (profile os)) :
    intAt z (plus (p.frame .bind (profile os)) i) =
      intAt m (plus (p.frame .bind (profile os)) i) := by
  apply intOutside fr
  intro j hj hit
  have bad := (retBelow g hit).2
  rw [plus,BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have nat := frameOffset g (d := i+j) (by omega)
  unfold plus at nat
  rw [nat] at bad;omega

theorem wordReturn (g : Geometry .bind (profile os) p)
    (fr : MemoryFrame (returnCell os p) m z) (i : Nat) (fit : i+8 ≤ frameSize .bind (profile os)) :
    z.readSize .q (plus (p.frame .bind (profile os)) i) =
      m.readSize .q (plus (p.frame .bind (profile os)) i) := by
  apply MemoryFrame.read64 fr
  intro j hj hit
  have bad := (retBelow g hit).2
  rw [plus,BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have nat := frameOffset g (d := i+j) (by omega)
  unfold plus at nat
  rw [nat] at bad;omega

end Quic.ShellUDP.Bind.X86_64.BindProof
