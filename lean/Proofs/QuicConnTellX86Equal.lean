import Proofs.QuicStreamTellX86Equal
import Proofs.QuicConnTellLinked
import Expected.QuicConnTellX86Machine
import Proofs.QuicConnTellClaim
import Proofs.QuicConnTellX86Complete

noncomputable section
namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.Room.X86_64.linux_equal,
      Quic.Action.X86_64.linux_equal,
      Quic.ConnHandle.X86_64.linux_equal,
      Quic.StreamAt.X86_64.linux_equal,
      Quic.Copy.X86_64.linux_equal,
      Quic.StreamTell.X86_64.linux_equal⟩
  | windows => exact ⟨Quic.Room.X86_64.windows_equal,
      Quic.Action.X86_64.windows_equal,
      Quic.ConnHandle.X86_64.windows_equal,
      Quic.StreamAt.X86_64.windows_equal,
      Quic.Copy.X86_64.windows_equal,
      Quic.StreamTell.X86_64.windows_equal⟩
  | macos => exact ⟨Quic.Room.X86_64.macos_equal,
      Quic.Action.X86_64.macos_equal,
      Quic.ConnHandle.X86_64.macos_equal,
      Quic.StreamAt.X86_64.macos_equal,
      Quic.Copy.X86_64.macos_equal,
      Quic.StreamTell.X86_64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Guest os at g
    change Loaded l g.invocation at e
    obtain ⟨v,_,⟨_,run,_,_⟩,abi,_⟩ := complete e g.images g.input rfl rfl
    exact ⟨v,run.complete e.geometry.separate deterministic (congrArg some abi.1)⟩
  · intro l g t e ret
    change Guest os at g
    change Cpu at t
    change Loaded l g.invocation at e
    obtain ⟨v,dst,⟨log,run,_,bound⟩,abi,zero,bank,report⟩ := complete e g.images g.input rfl rfl
    have eq := (run.complete e.geometry.separate deterministic (congrArg some abi.1)).2 t ret
    subst t
    have out := delivery e.geometry g.input bank report
    have acc := g.input.accounted e.geometry
    exact ⟨e.geometry,⟨log,run,bound⟩,abi,congrArg some zero,out,acc,out.keep acc⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,i,z,in1⟩ := g
    obtain ⟨b,i',z',in2⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,links,deps,send,top,q,state,streams⟩ := vis
    change i = i' at deps
    subst i'
    change a.b = b.b at same
    change a.tx = b.tx at send
    change (readRequest a.b (bytes a.initial.mem)).mask =
      (readRequest b.b (bytes b.initial.mem)).mask at q
    change readCursor a.b (bytes a.initial.mem) =
      readCursor b.b (bytes b.initial.mem) at state
    change a.slots.map Stream.mask = b.slots.map Stream.mask at streams
    obtain ⟨x,_,⟨xs,left,one,_⟩,abi,zero,_⟩ := complete e z in1 rfl rfl
    obtain ⟨y,_,⟨ys,right,two,_⟩,abi',zero',_⟩ := complete f z' in2 rfl rfl
    have heap := sameHeap in1 in2 top
    rw [heap,q,state,streams,send,same] at one
    have equal := one.pair two same links
    have eq := (left.complete e.geometry.separate deterministic (congrArg some abi.1)).2 t run
    have eq' := (right.complete f.geometry.separate deterministic (congrArg some abi'.1)).2 u run'
    subst t u
    exact ⟨_,_,left,right,congrArg some (zero.trans zero'.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.ConnTell.X86_64
