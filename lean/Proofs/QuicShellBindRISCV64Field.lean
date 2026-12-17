import Proofs.QuicShellBindField
import Proofs.QuicShellBindRISCV64Family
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


open Quic.ShellSockaddr.RISCV64 (read)

theorem emitField (e : Loaded c l p s) (t : RAMMachine) (hn : n < 5) (loc : Nat) (v : Word) :
    FieldWrite p ((model c).reader t) ((model c).reader (emit c p t loc (8 * n) v)) n v := by
  let u := stage p t loc 4
  let m := patchWord u (plus (c.physical p.list) (8 * n)) v
  refine ⟨?_,?_,?_⟩
  · intro x hit
    obtain ⟨i,hi,rfl⟩ := inRange (a := p.arg) (n := 176) hit
    change read m _ = read t _
    unfold Quic.ShellSockaddr.RISCV64.read m
    rw [e.contextMap _ hi,patchWord_outside _ _ _ _ ?_]
    · rfl
    intro j hj eq
    exact e.contextReport _ (contextByte e hi) ((BitVec.eq_of_toNat_eq eq).symm ▸ slotByte e hn hj)
  · change some (word m (c.physical (plus p.list (8 * n)))) = _
    rw [e.native.linear _ (by omega)]
    exact congrArg some (wordWrite u _ v)
  intro j hj diff
  change some (word m (c.physical (plus p.list (8 * j)))) = some (word t _)
  rw [e.native.linear _ (by omega)]
  apply congrArg some
  apply wordCongr
  intro a ha
  unfold m
  rw [patchWord_outside _ _ _ _ ?_]
  · rfl
  intro b hb eq
  have bad := BitVec.eq_of_toNat_eq eq
  unfold plus at bad
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at bad
  have neq := congrArg (fun v : Address => (v-c.physical p.list).toNat) bad
  simp only [BitVec.add_comm (c.physical p.list),BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
  omega

end Quic.ShellUDP.Bind.RISCV64.BindProof
