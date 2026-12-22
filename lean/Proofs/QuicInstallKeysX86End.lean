import Proofs.QuicInstallKeysX86Calls
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


def flagLog (base a : Val) : List Event := [⟨base+83,5,[(.read,a,8),(.write,a,8)]⟩]

theorem flagPath (e : Entry base s)
    (h : Returned base s t .tx (reference (input (pointers base s) s.mem.read)).keys) :
    ∃ u, Path base t (flagLog base (record (pointers base s))) u ∧ Written base s u ∧
      u.regs.rax = record (pointers base s)+368 ∧
      Post (bottom s) 1632 (pointers base s) s.mem.read u.mem.read := by
  have code := h.image e (Nat.le_of_eq (extent _).1)
  have path := single83 (s:=t) code h.pc h.live
  rw [h.space] at path
  let a := record (pointers base s)
  have effect : (op83 t).mem = t.mem.writeSize .q a (t.mem.readSize .q a ||| 3) := by
    unfold a
    rw [← h.space];rfl
  have away (x : Val) (far : ¬within a 8 x) : (op83 t).mem.read x = t.mem.read x := by
    rw [effect]
    apply writeN_outside
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.inputs.space.bound
      omega
    exact far (Quic.HkdfExtract.inside bound hi)
  have slots (i : Nat) (hi : i ≤ 6) :
      (op83 t).mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    apply away
    intro w
    have loc := slotByte e (n:=i) (by omega) hj
    have room := e.stackLower
    apply e.inputs.space.apart _ ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
    unfold within
    rw [bottomNat e]
    omega
  have post : Post (bottom s) 1632 (pointers base s) s.mem.read (op83 t).mem.read := by
    apply finish e.inputs h.progress
    · rw [← wordRead,← wordRead,effect]
      exact read_write_word _ _ _
    · exact away
  refine ⟨op83 t,path,⟨?_,h.live,?_,h.sp,⟨fun i hi => (slots _ (by omega)).trans (h.stack.1 i hi),?_⟩⟩,?_,post⟩
  · exact imageKept e (fun x h w => post.frame x ((off e).mp h) w)
  · have pc : t.rip = base+83 := h.pc
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  · have keep := slots 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at keep
    exact keep.trans h.stack.2
  · change t.regs.rax = _
    rw [h.result,atByte,BitVec.add_assoc];rfl

end Quic.InstallKeys.X86_64
