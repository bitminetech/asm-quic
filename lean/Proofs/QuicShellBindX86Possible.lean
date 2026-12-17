import Proofs.QuicShellBindX86Writer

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

open Quic.ShellSockaddr (Family nativeLength nativeFamily)

theorem getNat (m : Mem) (v : Address) :
    writer.get m v.toNat = some (m.read v) := by simp [writer,v.isLt]

theorem namePossible (os : OS) (p : Key) (u : Cpu) (fd : Word) (f : Family) :
    ∃ t, Reply os p env (.provider (.name fd f 32)) u t := by
  let ret (v : Word) (m : Mem) := {u with
    regs := {u.regs with rax := v, rsp := if os = OS.linux then u.regs.rsp else u.regs.rsp+8}
    rip := if os = OS.linux then u.rip+2 else u.mem.readSize .q u.regs.rsp
    ms := none
    mem := m
    flags := {u.flags with df := false}}
  obtain ⟨m,fr,src,len,same⟩ := writer.supply (a := profile os) (p := p) (map := id) u.mem
    (fun i hi j hj => plusInj _ (by omega) (by omega)) os fd f env
  have bytes (i : Nat) (hi : i < 32) :
      m.read (plus (addr (profile os) p) i) = nativeByte os f env i := by
    have a := src i hi
    rw [getNat] at a
    exact Option.some.inj a
  have sizes (i : Nat) (hi : i < 4) :
      m.read (plus (lenPtr (profile os) p) i) = sizeByte f i := by
    have a := len i hi
    rw [getNat] at a
    exact Option.some.inj a
  have outside (x : Address) (away : ¬ (area os p x ∨ supplied (profile os) p (.provider (.name fd f 32)) x)) :
      m.read x = u.mem.read x := by
    have result := same x.toNat (fun y hy eq => away (.inr (by
      have hit : x = y := BitVec.eq_of_toNat_eq eq
      rwa [hit])))
    rw [getNat,getNat] at result
    exact Option.some.inj result
  refine ⟨ret env.name m,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,?_,outside⟩
  refine ⟨?_,fun _ => ⟨sizeBytes m _ f sizes,?_,?_⟩⟩
  · change nativeInt _ env.name env.name
    unfold nativeInt;split <;> rfl
  · rw [platform_profile];exact familyBytes os m _ f env bytes
  · intro i lo hi
    have fit : nativeLength f ≤ 32 := by cases f <;> decide
    exact (bytes i (by omega)).trans (by simp [nativeByte,show i ≠ 0 by omega,show i ≠ 1 by omega])

end Quic.ShellUDP.Bind.X86_64.BindProof
