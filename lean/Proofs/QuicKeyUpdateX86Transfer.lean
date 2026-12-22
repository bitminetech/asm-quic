import Proofs.QuicKeyUpdateX86CopyCall
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


theorem ptrAligned (e : Entry base s) {i : Nat} (fit : i < 2024) (al : i % 8 = 0) :
    (field (pointers base s) i).toNat % 8 = 0 := by
  rw [e.inputs.loc fit]
  have := e.inputs.aligned
  omega

theorem saveTransfer (e : Entry base s) :
    Transfer base s (s.regs.rbx+1608) 1944 48 := by
  refine ⟨by decide,by decide,by decide,
    (e.inputs.span (i:=1608) (k:=48) (by decide) (by decide)).bound,?_,?_⟩
  · intro a ha hb
    change within (field (pointers base s) 1944) 48 a at ha
    change within (field (pointers base s) 1608) 48 a at hb
    have := e.inputs.loc (i:=1944) (by decide)
    have := e.inputs.loc (i:=1608) (by decide)
    unfold within at *
    omega
  · exact ⟨ptrAligned e (i:=1944) (by decide) (by decide),
      ptrAligned e (i:=1608) (by decide) (by decide)⟩

theorem moveTransfer (e : Entry base s) :
    Transfer base s (s.regs.rbx+1896) 1608 48 := by
  refine ⟨by decide,by decide,by decide,
    (e.inputs.span (i:=1896) (k:=48) (by decide) (by decide)).bound,?_,?_⟩
  · intro a ha hb
    change within (field (pointers base s) 1608) 48 a at ha
    change within (field (pointers base s) 1896) 48 a at hb
    have := e.inputs.loc (i:=1608) (by decide)
    have := e.inputs.loc (i:=1896) (by decide)
    unfold within at *
    omega
  · exact ⟨ptrAligned e (i:=1608) (by decide) (by decide),
      ptrAligned e (i:=1896) (by decide) (by decide)⟩

theorem secretTransfer (e : Entry base s) (d : Side) :
    Transfer base s (work s+32) d.slot 32 := by
  refine ⟨by cases d <;> decide,by decide,by cases d <;> decide,(workSpan e).bound,?_,?_⟩
  · exact fun a ha hb => (e.inputs.slotSpan d).apart a ha (e.inputs.scratch a hb)
  · refine ⟨ptrAligned e (by cases d <;> decide) (by cases d <;> decide),?_⟩
    rw [tmpNat e]
    have := e.stackAlign
    have := e.stackLower
    omega


theorem storeOutside (e : Entry base s) {n : Nat} (lo : 7 ≤ n) (hi : n ≤ 18) {z : Val}
    (mem : u.mem = t.mem.writeSize .q (spillAddress s n) z) :
    Outside (bottom s) 1856 t.mem.read u.mem.read := by
  intro a h
  rw [mem]
  apply writeAway e _ _ _ (by omega) hi
  have := e.stackLower
  unfold within at h
  rw [bottomNat e] at h
  unfold outside
  omega

theorem Resident.store (r : Resident base s t) (e : Entry base s) {n : Nat}
    (lo : 7 ≤ n) (hi : n ≤ 18) (z : Val)
    (mem : u.mem = t.mem.writeSize .q (spillAddress s n) z)
    (live : u.ms = none) (df : u.flags.df = false) (owner : u.regs.rbx = s.regs.rbx) :
    Resident base s u := by
  have f := storeOutside e lo hi mem
  refine ⟨live,df,⟨?_,?_⟩,owner,r.frame.trans (f.framed _)⟩
  · intro i h
    rw [mem,read_other_word e _ _ (by omega) hi (by omega)]
    exact r.stack.1 i h
  · have eq := read_other_word (i:=0) (k:=n) e t.mem z (by decide) hi (by omega)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    rw [mem]
    exact eq.trans r.stack.2

def pushReturn (base : Val) (s t : Cpu) (target : Val) (ra : Nat) :=
  {t with regs := {t.regs with rsp := inner s}, rip := target, mem := t.mem.writeSize .q (inner s) (offset base ra)}

theorem pushed (r : Resident base s t) (e : Entry base s) (target : Val) (ra : Nat)
    (fit : ra < 444) : Prepared base s (pushReturn base s t target ra) ra :=
  ⟨r.store (u:=pushReturn base s t target ra) e (n:=18) (by decide) (by decide) (offset base ra) rfl r.live r.df r.owner,
    rfl,read_write_word _ _ _,fit⟩

theorem pushedOutside (e : Entry base s) (t : Cpu) (target : Val) (ra : Nat) :
    Outside (bottom s) 1856 t.mem.read (pushReturn base s t target ra).mem.read :=
  storeOutside (t:=t) (u:=pushReturn base s t target ra) e (n:=18) (by decide) (by decide) (z:=offset base ra) rfl

theorem stableTemp (e : Entry base s) {n : Nat} (range : n = 18 ∨ n = 9 ∨ n = 8)
    (m : Mem) (z : Val) :
    Quic.ExpandLabel.collect (m.writeSize .q (spillAddress s n) z).read (work s+32) 32 =
    Quic.ExpandLabel.collect m.read (work s+32) 32 := by
  apply Quic.ExpandLabel.collect_eq
  intro i hi
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have a := congrArg BitVec.toNat eq
  have := e.stackLower
  have := e.stackUpper
  have b : (work s+32).toNat+32 ≤ 2^64 := (workSpan e).bound
  rw [Quic.DeriveKeys.pos b hi,tmpNat e,slotByte e (by omega) hj] at a
  omega

end Quic.KeyUpdate.X86_64
