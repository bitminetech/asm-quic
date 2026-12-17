import Proofs.QuicShellBindRISCV64Writer
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellSockaddr (Family nativeLength nativeFamily)

open Quic.ShellSockaddr.RISCV64 (read)

theorem namePossible (e : Loaded c l p s) (u : RAMMachine) (v : Word)
    (pc : u.regs.get? .PC = some v) (fd : Word) (f : Family) :
    ∃ t, Reply c p env (.provider (.name fd f 32)) u t := by
  obtain ⟨m,fr,src,len,same⟩ := writer.supply u (physicalLocations e) .linux fd f env
  let t := {m with regs := (put (put (put u .x10 env.name) .nextPC (v+4)) .PC (v+4)).regs}
  have bytes (i : Nat) (hi : i < 32) :
      read m (c.physical (plus (addr .linuxRV p) i)) = nativeByte .linux f env i := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [show m.mem[(c.physical (plus (addr .linuxRV p) i)).toNat]? = some _ from src i hi]
    rfl
  have sizes (i : Nat) (hi : i < 4) :
      read m (c.physical (plus (lenPtr .linuxRV p) i)) = sizeByte f i := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [show m.mem[(c.physical (plus (lenPtr .linuxRV p) i)).toNat]? = some _ from len i hi]
    rfl
  refine ⟨t,⟨env.name,v,pc,rfl,?_⟩,fr,?_⟩
  · refine ⟨rfl,fun _ => ⟨sizeBytes c m _ f sizes,familyBytes c m _ f env bytes,?_⟩⟩
    intro i lo hi
    have fit : nativeLength f ≤ 32 := by cases f <;> decide
    exact (bytes i (by omega)).trans (by simp [nativeByte,show i ≠ 0 by omega,show i ≠ 1 by omega])
  · intro i away
    exact same i (fun x hx => away (c.physical x) ⟨x,hx,rfl⟩)

end Quic.ShellUDP.Bind.RISCV64.BindProof
