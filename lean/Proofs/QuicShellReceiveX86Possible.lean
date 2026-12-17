import Proofs.QuicShellReceiveX86Writer
import Proofs.QuicShellReceiveImage

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (nativeFamily nativeLength)

theorem getNat (m : Mem) (v : Address) :
    writer.get m v.toNat = some (m.read v) := by simp [writer,v.isLt]

theorem possible (g : Geometry .receive (profile os) p) (room : off+2112 ≤ p.extent)
    (u : Cpu) (k : Nat) (fd : Word) :
    ∃ t, Reply os p env (.recvfrom k off (ShellReceive.request os fd)) u t := by
  let ret (v : Word) (m : Mem) := {u with
    regs := {u.regs with rax := v, rsp := if os = OS.linux then u.regs.rsp else u.regs.rsp+8}
    rip := if os = OS.linux then u.rip+2 else u.mem.readSize .q u.regs.rsp
    ms := none
    mem := m
    flags := {u.flags with df := false}}
  cases eq : env k with
  | error =>
    refine ⟨ret (-1) u.mem,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,?_,fun _ _ => rfl⟩
    rw [Returned,eq]
    change failed (platform (profile os)) (-1)
    rw [platform_profile]
    cases os <;> unfold failed <;> decide
  | received d =>
    obtain ⟨m,fr,src,data,same⟩ := writer.supply u.mem (locations g room) d
    let v := BitVec.ofNat 64 d.payload.length
    have bytes (i : Nat) (hi : i < 32) :
        m.read (plus (buffers (profile os) p off).input i) = nativeByte os d i := by
      have a := src i hi
      rw [getNat,platform_profile] at a
      exact Option.some.inj a
    have outside (x : Address) (away : ¬ (area os p x ∨ osWrites (profile os) p off x)) :
        m.read x = u.mem.read x := by
      have result := same x.toNat (fun y hy eq => away (.inr (by
        have hit : x = y := BitVec.eq_of_toNat_eq eq
        rwa [hit])))
      rw [getNat,getNat] at result
      exact Option.some.inj result
    refine ⟨ret v m,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,?_,outside⟩
    rw [Returned,eq]
    change succeeded (platform (profile os)) v d.payload.length ∧ Delivered (profile os) p off d m.read (familyWord os m)
    refine ⟨?_,⟨?_,?_,?_⟩⟩
    · rw [platform_profile]
      unfold succeeded
      split
      · apply BitVec.eq_of_toNat_eq
        simp [v,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
        <;> omega
      · rfl
    · rw [platform_profile]
      exact familyBytes os m _ d bytes
    · intro i lo hi
      have fit : nativeLength d.family ≤ 32 := by cases d.family <;> decide
      exact (bytes i (by omega)).trans (by simp [nativeByte,show i ≠ 0 by omega,show i ≠ 1 by omega])
    · intro i hi
      have result := data i hi
      rw [getNat] at result
      exact Option.some.inj result

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
