import Proofs.QuicCertExtsRISCV64SearchTable

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

structure Pending (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target)
    (i : Nat) (critical : Bool) : Prop where
  ready : Ready a s pc i d.count
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)
  first : HasWord s 23 (BitVec.ofNat 64 d.pos)
  widthWord : HasWord s 24 (BitVec.ofNat 64 d.width)
  packedWord : HasWord s 26 (d.suffix)
  criticalWord : HasWord s 25 ((if critical then 1 else 0))

theorem Pending.keep {off pc : Nat} (c : Pending a s off d i critical)
    (kept : Kept s t) (r : Ready a t pc i d.count)
    :
    Pending a t pc d i critical :=
  ⟨r,kept.limit _ c.limit,
   kept.oid _ c.first,
   kept.width _ c.widthWord,
   kept.packed _ c.packedWord,
   kept.critical _ c.criticalWord⟩

theorem Pending.unchanged {off pc : Nat} (c : Pending a s off d i critical)
    (kept : Kept s t) (r : Ready a t pc i d.count)
    :
    Pending a t pc d i critical :=
  c.keep kept r

def FieldResult (a : Invocation) (s : RAMMachine) (j : Site) (d : Target) (base p : Nat)
    (critical : Bool) : Option Der.Header → Prop
  | none => Live a s 562
  | some h => Pending a s (unpackOffset j 5) d (base+p) critical ∧
      Values s h.tag.toNat (base+h.start) (base+h.stop)

theorem fieldRead (e : Loaded load a) (j : Site) (kind : j = .field ∨ j = .octets)
    {base p : Nat} {x : Input}
    (c : Pending a s (prepOffset j 0) d (base+p) critical)
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop) (fit : p ≤ x.size) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (readLog a.b j base x p) s t ∧
      (∀ z, next x p = some z → Work .linuxRV a.b (bytes a s) (bytes a t)) ∧
      FieldResult a t j d base p critical (next x p) := by
  obtain ⟨t,path,res⟩ := readNext e j w fit c.ready
    (by rw [stop];rcases kind with rfl|rfl <;> exact c.limit)
  refine ⟨t,path,?_⟩
  cases pick : next x p with
  | none =>
    rw [pick] at res
    exact ⟨(by intro z h;cases h),res⟩
  | some z =>
    rw [pick,ReadResult] at res
    exact ⟨fun _ _ => res.delta.area,c.keep res.kept res.ready,res.fields⟩

end Quic.CertExts.RISCV64
