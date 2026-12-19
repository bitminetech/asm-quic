import Proofs.QuicTPWriteRISCV64Length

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

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def BodyTrace (a : Invocation) (x : Input) (es : List (Observation CallLog)) : Prop :=
  ∃ calls, LimitTrace a x calls ∧
    es = calls ++ (idsLog a.b x ++ lengthLog a.b).map Observation.step

variable {es fs : List (Observation CallLog)}

theorem BodyTrace.public (e : Loaded l a) {b : Invocation} {l' : Load .linuxRV}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : BodyTrace a x es) (d : BodyTrace b x fs) : es = fs := by
  obtain ⟨cs,left,rfl⟩ := h
  obtain ⟨ds,right,rfl⟩ := d
  rw [left.public e f same right,same]

theorem BodyTrace.limit (h : BodyTrace a x es) (valid : Valid x) : cost charge es ≤ 4445 := by
  obtain ⟨cs,c,rfl⟩ := h
  rw [costAppend,costSteps,List.length_append]
  have := c.limit
  have := idsLength a.b valid
  have : (lengthLog a.b).length = 4 := rfl
  omega

theorem Cursor.body {m₀ : Bytes} (h : Cursor l a m [] 36 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (packetInit : SamePacket a.b m₀ m) (z : Environment a) :
    ∃ t es, Route engine .linuxRV a.b (children a) es s t ∧ BodyTrace a x es ∧
      Ready l a m m₀ x t := by
  obtain ⟨u,cs,run,trace,c⟩ := h.limitsRun e input initial z
  obtain ⟨v,ids,safe,d⟩ := c.ids e input initial
  obtain ⟨t,store,allowed,r⟩ := d.record e initial packetInit
  have tailRun := ids.append store
  exact ⟨t,_,run.append (.block tailRun.path (safe.append allowed)),⟨cs,trace,rfl⟩,r⟩

end Quic.TPWrite.RISCV64
