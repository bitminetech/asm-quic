import Proofs.QuicStreamTellRISCV64Equal
import Proofs.QuicConnTellLinked
import Expected.QuicConnTellRISCV64Machine
import Proofs.QuicConnTellClaim
import Proofs.QuicConnTellRISCV64Complete

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

theorem childProof : contracts := by
  exact ⟨Quic.Room.RISCV64.linux_equal,
      Quic.Action.RISCV64.linux_equal,
      Quic.ConnHandle.RISCV64.linux_equal,
      Quic.StreamAt.RISCV64.linux_equal,
      Quic.Copy.RISCV64.linux_equal,
      Quic.StreamTell.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ (childProof)
  · intro l g e
    change Guest at g
    change Loaded l g.invocation at e
    obtain ⟨v,_,⟨_,run,_,_⟩,abi,_⟩ := complete e g.images g.input rfl rfl
    exact ⟨v,run.complete e.geometry.separate deterministic abi.1⟩
  · intro l g t e ret
    change Guest at g
    change RAMMachine at t
    change Loaded l g.invocation at e
    obtain ⟨v,dst,⟨log,run,_,bound⟩,abi,zero,bank,report⟩ := complete e g.images g.input rfl rfl
    have eq := (run.complete e.geometry.separate deterministic abi.1).2 t ret
    subst t
    have out := delivery e.geometry g.input bank report
    have acc := g.input.accounted e.geometry
    exact ⟨e.geometry,⟨log,run,bound⟩,abi,zero,out,acc,out.keep acc⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
    obtain ⟨a,i,z,in1⟩ := g
    obtain ⟨b,i',z',in2⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,links,deps,send,top,q,state,streams⟩ := vis
    change i = i' at deps
    subst i'
    change a.b = b.b at same
    change a.tx = b.tx at send
    change (readRequest a.b (bytes a a.initial)).mask =
      (readRequest b.b (bytes b b.initial)).mask at q
    change readCursor a.b (bytes a a.initial) =
      readCursor b.b (bytes b b.initial) at state
    change a.slots.map Stream.mask = b.slots.map Stream.mask at streams
    obtain ⟨x,_,⟨xs,left,one,_⟩,abi,zero,_⟩ := complete e z in1 rfl rfl
    obtain ⟨y,_,⟨ys,right,two,_⟩,abi',zero',_⟩ := complete f z' in2 rfl rfl
    have heap := sameHeap in1 in2 top
    erw [heap,q,state,streams,send,same] at one
    have equal := one.pair two same links
    have eq := (left.complete e.geometry.separate deterministic abi.1).2 t run
    have eq' := (right.complete f.geometry.separate deterministic abi'.1).2 u run'
    subst t u
    have x0 : x.regs.get? .x10 = some 0 := zero
    have y0 : y.regs.get? .x10 = some 0 := zero'
    exact ⟨_,_,left,right,x0.trans y0.symm,equal⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.ConnTell.RISCV64
