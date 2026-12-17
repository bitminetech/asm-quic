import Proofs.QuicShellReceiveRISCV64Steps
import Proofs.QuicShellReceiveJournal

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

theorem line (e : Loaded c l p s) {j : Nat} (ok : i+8 ≤ p.extent) (hj : j < 8) :
    c.physical (plus p.list i) + BitVec.ofNat 64 j = c.physical (plus p.list (i+j)) := by
  rw [e.native.linear _ (by omega),e.native.linear _ (by omega),plus_add]

theorem wordPreserved (e : Loaded c l p s) (ok : i+8 ≤ p.extent)
    (same : ∀ j, i ≤ j → j < i+8 →
      read t (c.physical (plus p.list j)) = read u (c.physical (plus p.list j))) :
    word t (c.physical (plus p.list i)) = word u (c.physical (plus p.list i)) := by
  have each (j : Nat) (hj : j < 8) :
      read t (c.physical (plus p.list i) + BitVec.ofNat 64 j) =
      read u (c.physical (plus p.list i) + BitVec.ofNat 64 j) := by
    rw [line e ok hj]; exact same _ (by omega) (by omega)
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),each 3 (by decide),each 2 (by decide),each 1 (by decide),same i (by omega) (by omega)]
  rfl

theorem eventByte (e : Loaded c l p s) (hi : i < p.extent) :
    (c.events p).Contains (c.physical (plus p.list i)) := by
  rw [e.native.linear _ hi]
  have h := offset_in e.native.eventsValid (inside_offset e.native.eventsValid
    (d := 0) (w := p.extent) (by simp [Layout.events]) (by omega)) hi
  simpa [plus,Layout.events] using h

structure LoopState (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off loc : Nat) (t : RAMMachine) : Prop extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  list : t.regs.get? .x18 = some p.list
  index : t.regs.get? .x19 = some (BitVec.ofNat 64 i)
  log : Journal p w past off ((model c).reader s) ((model c).reader t)

structure Cursor (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (outer : Bool) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off (if outer then 34 else 56) t where
  selected : outer = false → ∀ fd, w.sockets[i]? = some fd → t.regs.get? .x20 = some fd

theorem start_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w) :
    ∃ t, Segment (engine c p env) p.ret s (beginPlan p .linuxRV) t ∧
      Cursor c p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨v,pre,f⟩ := prologue (env := env) e
  have j := Journal.start input
  have min := j.minimum
  have high := j.high
  have bytes (i : Nat) (bound : i < p.extent) :
      read v (c.physical (plus p.list i)) = read s (c.physical (plus p.list i)) := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [f.outside _ (e.native.apart _ (eventByte e bound))]
  have kept : Kept p (w.offset+w.used) ((model c).reader s) ((model c).reader v) :=
    ⟨fun i _ hi _ => congrArg some (wordPreserved e (i := i) (by omega)
       (fun k _ _ => bytes k (by omega))),fun i _ hi => bytes i (by omega)⟩
  have same := j.keep kept (congrArg some (wordPreserved e (i := 16) (by omega)
    (fun k _ _ => bytes k (by omega))))
  let v14 := update p v 28 2 .x9 p.arg
  obtain ⟨run14,f14⟩ := step28 e f.toAt p.arg ((f.regs _ (by decide)).trans e.arg)
  let v15 := update p v14 30 2 .x18 p.list
  obtain ⟨run15,f15⟩ := step30 e f14 p.list ((updateOther p v 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans ((f.regs _ (by decide)).trans e.list))
  let v16 := update p v15 32 2 .x19 0
  obtain ⟨run16,f16⟩ := step32 e f15
  exact ⟨v16,(((pre.append run14).append run15).append run16),⟨⟨f16,
    ((updateOther p v15 32 2 .x19 .x9 0 (by decide) (by decide) (by decide)).trans ((updateOther p v14 30 2 .x18 .x9 p.list (by decide) (by decide) (by decide)).trans (updateHit p v 28 2 .x9 p.arg (by decide)))),
    ((updateOther p v15 32 2 .x19 .x18 0 (by decide) (by decide) (by decide)).trans (updateHit p v14 30 2 .x18 p.list (by decide))),
    (updateHit p v15 32 2 .x19 0 (by decide)),same⟩,by simp⟩⟩

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
