import Proofs.QuicRefAckedRISCV64Loaded
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}


theorem StreamStart.ready (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0)
    (i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)) :
    ∃ z : StreamAcked.RISCV64.Deployment (d.load .stream) (streamInvoke a d s i),
      z.children = links ∧ StreamAcked.RISCV64.Ready (d.load .stream) (streamInvoke a d s i) z := by
  obtain ⟨eng,⟨recov⟩,im⟩ := h.images e env kind live
  have entry := h.loaded (i := i) e env im
  have r := im.insert
  have m := im.move
  have f := im.loss
  have use := fun t (ok : StreamAcked.RISCV64.CallFrame (streamInvoke a d s i) t) => h.more ok
  have wide := fun t (ok : StreamAcked.RISCV64.lossFrame (streamInvoke a d s i) t) => h.wide ok
  refine ⟨⟨links,eng,recov⟩,rfl,entry,
    ⟨r.valid,r.state,r.stack,r.separate,r.listValid,r.listLinear,
      fun t fr => r.listCount t (use t fr),fun t fr => r.listWords t (use t fr),
      fun b t fr => r.fetch b t (use t fr)⟩,
    ⟨m.misa,m.supervisor,m.machine,m.body,m.heap,m.remove,m.protectedText,m.bodyAligned,m.heapAligned,
      fun b t fr => m.bodyFetch b t (use t fr),fun t fr => m.heapFetch t (use t fr),
      fun t fr => m.removeFetch t (use t fr)⟩,
    ⟨f.image,f.protectedText,fun t fr => f.live t (wide t fr),
      fun t fr => f.translation t (wide t fr),
      fun t fr v n w => f.loads t (wide t fr) v n (h.read e w),
      fun t fr v n w => f.stores t (wide t fr) v n (h.write e w),
      f.listValid,f.listLinear,fun t fr => f.listCount t (wide t fr),
      fun t fr => f.listWords t (wide t fr),fun t fr => f.wrapperFetch t (wide t fr),
      fun t fr => f.childFetch t (wide t fr)⟩,?_⟩
  intro reg member
  apply h.scratch
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
  exact member.imp_right fun h1 => by
    rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Quic.RefAcked.RISCV64
