import Expected.QuicHandshakeCompleteRISCV64DiscardEnv
import Proofs.QuicHandshakeCompleteRISCV64DiscardAdmit
import Proofs.QuicDiscardSpaceRISCV64Dispatch

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

variable {p : DiscardPlacement d}

theorem DiscardArgs.mappingEq (h : DiscardArgs a s) (e : Loaded l a) (i : ActualInput a d s) :
    SameMapping a d (discardCall a d s i) :=
  ⟨h.layout e d,rfl,rfl,h.fixed.1,fun v st sp => h.writes v (fun hit => hit.elim st sp)⟩

theorem DiscardArgs.ready (h : DiscardArgs a s) (e : Loaded l a)
    (env : DiscardEnv a p) (i : ActualInput a d s) :
    ∃ z : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) (discardCall a d s i),
      z.calls = p.calls ∧ DiscardSpace.Machine.RISCV64.Ready (d.load .discard) (discardCall a d s i) z := by
  have im := env.images _ (h.mappingEq e i)
  obtain ⟨space⟩ := im.space
  exact ⟨⟨p.calls,p.timer,space⟩,rfl,h.loaded e env.code i,im.records,im.free,im.timer,h.scratch⟩

theorem DiscardArgs.run (h : DiscardArgs a s) (e : Loaded l a)
    (env : DiscardEnv a p) (i : ActualInput a d s) :
    ∃ (z : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) (discardCall a d s i)), ∃ log t,
      DiscardSpace.Machine.RISCV64.Ready (d.load .discard) (discardCall a d s i) z ∧
      DiscardSpace.Machine.RISCV64.Completed (discardCall a d s i) z log t ∧
      DiscardRun a p s log t ∧ (∀ u, discardRaw a p s u → t = u) := by
  obtain ⟨z,link,ready⟩ := h.ready e env i
  obtain ⟨log,t,done⟩ := DiscardSpace.Machine.RISCV64.total ready
  have m := h.mappingEq e i
  obtain ⟨run,stop⟩ := done.firstReturn ready.loaded
  rw [m.buffersEq,link] at run stop
  exact ⟨z,log,t,ready,done,⟨run,_,z,rfl,m,link,ready,done.path⟩,stop⟩

end Quic.HandshakeComplete.Machine.RISCV64
