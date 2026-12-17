import Proofs.QuicShellReceiveARM64Writer
import Proofs.QuicShellReceiveImage

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (nativeFamily nativeLength)

theorem getNat (m : Memory) (v : Address) :
    writer.get m v.toNat = some (m.read8 v) := by simp [writer,v.isLt]

theorem possible (g : Geometry .receive (profile os) p) (room : off+2112 ≤ p.extent)
    (u : State) (k : Nat) (fd : Word) :
    ∃ t, Reply os p env (.recvfrom k off (ShellReceive.request os fd)) u t := by
  let ret (v : Word) (m : Memory) := {u with
    status := .Running
    mem := m
    regs := u.regs.write 0 v, pc := if os = OS.linux then u.pc+4 else reg u 30}
  have keeps (v : Word) (m : Memory) : Preserved u (ret v m) := by
    refine ⟨?_,fun _ _ _ => rfl,rfl⟩
    intro j lo hi
    have nz : j ≠ 0#5 := by intro eq;subst j;revert lo;decide
    simp [reg,ret,RegFile.read,RegFile.write,nz,Ne.symm nz]
  cases eq : env k with
  | error =>
    refine ⟨ret (-1) u.mem,rfl,rfl,rfl,keeps _ _,fun _ _ => rfl,?_,rfl,fun _ _ ok => ok⟩
    rw [Returned,eq]
    change failed (platform (profile os)) (-1)
    rw [platform_profile]
    cases os <;> unfold failed <;> decide
  | received d =>
    obtain ⟨m,fr,src,data,same⟩ := writer.supply u.mem (locations g room) d
    let v := BitVec.ofNat 64 d.payload.length
    have bytes (i : Nat) (hi : i < 32) :
        m.read8 (plus (buffers (profile os) p off).input i) = nativeByte os d i := by
      have a := src i hi
      rw [getNat,platform_profile] at a
      exact Option.some.inj a
    have outside (x : Address) (away : ¬ (area os p x ∨ osWrites (profile os) p off x)) :
        m.read8 x = u.mem.read8 x := by
      have result := same x.toNat (fun y hy eq => away (.inr (by
        have hit : x = y := BitVec.eq_of_toNat_eq eq
        rwa [hit])))
      rw [getNat,getNat] at result
      exact Option.some.inj result
    refine ⟨ret v m,rfl,rfl,rfl,keeps _ _,outside,?_,funext fr.1,fr.2⟩
    rw [Returned,eq]
    change succeeded (platform (profile os)) v d.payload.length ∧ Delivered (profile os) p off d m.read8 (familyWord os m)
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

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
