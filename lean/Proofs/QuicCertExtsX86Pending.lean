import Proofs.QuicCertExtsX86SearchTable

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

structure Pending (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target)
    (i : Nat) (critical : Bool) : Prop where
  ready : Ready a s pc i d.count
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop
  first : wordAt (bytes s.mem) (localAt a.b 0) = BitVec.ofNat 64 d.pos
  widthWord : wordAt (bytes s.mem) (localAt a.b 8) = BitVec.ofNat 64 d.width
  packedWord : wordAt (bytes s.mem) (localAt a.b 24) = d.suffix
  criticalWord : wordAt (bytes s.mem) (localAt a.b 16) = (if critical then 1 else 0)

theorem savedLocal (e : Loaded load a) {j : Nat} (hj : j+8 ≤ 32)
    (change : DerChange os.profile a.b (bytes s.mem) (bytes t.mem)) :
    wordAt (bytes t.mem) (localAt a.b j) = wordAt (bytes s.mem) (localAt a.b j) := by
  have cell := localCell e.geometry hj
  exact change.locals _ (by have := cell.2.1;omega) cell.2.2

theorem Pending.keep {off pc : Nat} (c : Pending a s off d i critical)
    (e : Loaded load a) (kept : Kept s t) (r : Ready a t pc i d.count)
    (change : DerChange os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Pending a t pc d i critical :=
  ⟨r,kept.limit.trans c.limit,
   (savedLocal (s := s) (t := t) e (j := 0) (by decide) change).trans c.first,
   (savedLocal (s := s) (t := t) e (j := 8) (by decide) change).trans c.widthWord,
   (savedLocal (s := s) (t := t) e (j := 24) (by decide) change).trans c.packedWord,
   (savedLocal (s := s) (t := t) e (j := 16) (by decide) change).trans c.criticalWord⟩

theorem Pending.unchanged {off pc : Nat} (c : Pending a s off d i critical)
    (e : Loaded load a) (kept : Kept s t) (r : Ready a t pc i d.count)
    (eq : bytes t.mem = bytes s.mem) :
    Pending a t pc d i critical :=
  c.keep e kept r (by rw [eq];exact ⟨ChangedWithin.refl _ _ _,fun _ _ _ => rfl⟩)

def FieldResult (a : Invocation os) (s : Cpu) (j : Site) (d : Target) (base p : Nat)
    (critical : Bool) : Option Der.Header → Prop
  | none => Live a s 864
  | some h => Pending a s (unpackOffset j 5) d (base+p) critical ∧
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
    exact ⟨fun _ _ => res.delta.area,c.keep e res.kept res.ready res.delta,res.fields⟩

end Quic.CertExts.X86_64
