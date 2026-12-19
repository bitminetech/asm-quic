import Proofs.QuicTPWriteAppend
import Proofs.QuicTPWriteRISCV64SendScope

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

structure Advanced (l : Load .linuxRV) (a : Invocation) (k : Fin 6) (key v : Varint) (off : Nat) (s t : RAMMachine) : Prop where
  pc : At (a := a) l t (moveBase (integerIndex k) + 18)
  data : Appended .linuxRV a.b (bytes a s) (bytes a t) off (TPInt.encode key v)
  dst : HasWord t 10 (dest a.b (off+(TPInt.encode key v).length))
  sp : HasWord t 2 (a.b.fp .linuxRV)
  kept : ∀ j ∈ [Register.x8,.x9,.x18], t.regs.get? j = s.regs.get? j

theorem integer (e : Loaded l a) (z : Environment a) (p : At (a := a) l s (putBegin k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (id : HasWord s 11 (BitVec.ofNat 64 key.val))
    (val : HasWord s 12 (BitVec.ofNat 64 v.val)) (cursor : HasWord s 10 (dest a.b off))
    (room : wordAt (bytes a s) (field .linuxRV a.b 16) = 17)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) es s t ∧ IntegerTrace a k key v off es ∧
      Advanced l a k key v off s t := by
  obtain ⟨u,path,h⟩ := send (key := key) (v := v) e z p sp id val cursor room
  obtain ⟨w,t,es,route,trace,back,c,out⟩ := h.ready.fieldRun e z h.memory.dest fit
  have run := Route.append (Route.block path.path (sendScope e k)) route
  refine ⟨t,_,run,⟨es,trace,rfl⟩,c.pc,h.memory.appended e.geometry back.result c.data out,
    c.dst,c.sp,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact (c.kept _ (by simp [ScratchRegister])).trans ((back.kept 1).trans
      (h.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact (c.kept _ (by simp [ScratchRegister])).trans ((back.kept 2).trans
      (h.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact (c.kept _ (by simp [ScratchRegister])).trans ((back.kept 3).trans
      (h.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))

end Quic.TPWrite.RISCV64
