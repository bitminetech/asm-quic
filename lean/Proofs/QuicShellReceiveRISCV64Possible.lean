import Proofs.QuicShellReceiveRISCV64Writer
import Proofs.QuicShellReceiveImage

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

open Quic.ShellSockaddr (nativeFamily nativeLength)

theorem possible (e : Loaded c l p s) (room : off+2112 ≤ p.extent)
    (u : RAMMachine) (pc : u.regs.get? .PC = some (plus p.entry 114)) (k : Nat) (fd : Word) :
    ∃ t, Reply c p env (.recvfrom k off (ShellReceive.request .linux fd)) u t := by
  let pos := plus p.entry 114
  let ret (v : Word) (m : RAMMachine) := {m with
    regs := (put (put (put u .x10 v) .nextPC (pos+4)) .PC (pos+4)).regs}
  cases eq : env k with
  | error =>
    refine ⟨ret (-1) u,⟨-1,pos,pc,rfl,?_⟩,RetainsRAM.refl u,fun _ _ => rfl⟩
    rw [Returned,eq]
    change failed .linux (-1)
    unfold failed;decide
  | received d =>
    obtain ⟨m,fr,src,data,same⟩ := writer.supply u (physicalLocations e room) d
    let v := BitVec.ofNat 64 d.payload.length
    have bytes (i : Nat) (hi : i < 32) :
        read m (c.physical (plus (buffers .linuxRV p off).input i)) = nativeByte .linux d i := by
      unfold Quic.ShellSockaddr.RISCV64.read
      rw [show m.mem[(c.physical (plus (buffers .linuxRV p off).input i)).toNat]? = some _ from src i hi]
      rfl
    refine ⟨ret v m,⟨v,pos,pc,rfl,?_⟩,fr,?_⟩
    · rw [Returned,eq]
      refine ⟨rfl,⟨familyBytes c m _ d bytes,?_,?_⟩⟩
      · intro i lo hi
        have fit : nativeLength d.family ≤ 32 := by cases d.family <;> decide
        exact (bytes i (by omega)).trans (by simp [nativeByte,show i ≠ 0 by omega,show i ≠ 1 by omega])
      · intro i hi
        change read m (c.physical (plus (plus p.list off+64) i)) = _
        unfold Quic.ShellSockaddr.RISCV64.read
        rw [show m.mem[(c.physical (plus (plus p.list off+64) i)).toNat]? = some _ from data i hi]
        rfl
    · intro i away
      exact same i (fun x hx => away (c.physical x) ⟨x,hx,rfl⟩)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
