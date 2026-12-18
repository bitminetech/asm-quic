import Proofs.QuicCertExtsARM64SearchTable

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

structure Pending (a : Invocation os) (s : State) (pc : Nat) (d : Target)
    (i : Nat) (critical : Bool) : Prop where
  ready : Ready a s pc i d.count
  limit : reg s 22 = BitVec.ofNat 64 d.stop
  first : reg s 25 = BitVec.ofNat 64 d.pos
  widthWord : reg s 26 = BitVec.ofNat 64 d.width
  packedWord : reg s 28 = d.suffix
  criticalWord : reg s 27 = (if critical then 1 else 0)

theorem Pending.keep {off pc : Nat} (c : Pending a s off d i critical)
    (kept : Kept s t) (r : Ready a t pc i d.count)
    :
    Pending a t pc d i critical :=
  ⟨r,kept.limit.trans c.limit,
   kept.oid.trans c.first,
   kept.width.trans c.widthWord,
   kept.packed.trans c.packedWord,
   kept.critical.trans c.criticalWord⟩

theorem Pending.unchanged {off pc : Nat} (c : Pending a s off d i critical)
    (kept : Kept s t) (r : Ready a t pc i d.count)
    :
    Pending a t pc d i critical :=
  c.keep kept r

def FieldResult (a : Invocation os) (s : State) (j : Site) (d : Target) (base p : Nat)
    (critical : Bool) : Option Der.Header → Prop
  | none => Live a s 728
  | some h => Pending a s (unpackOffset j 4) d (base+p) critical ∧
      Values s h.tag.toNat (base+h.start) (base+h.stop)

theorem fieldRead (e : Loaded load a) (j : Site) (kind : j = .field ∨ j = .octets)
    {base p : Nat} {x : Input}
    (c : Pending a s (prepOffset j 0) d (base+p) critical)
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop) (fit : p ≤ x.size) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (readLog a.b os j base x p) s t ∧
      (∀ z, next x p = some z → Work os.profile a.b (bytes s.mem) (bytes t.mem)) ∧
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

end Quic.CertExts.ARM64
