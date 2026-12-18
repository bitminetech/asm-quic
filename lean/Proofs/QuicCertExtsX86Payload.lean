import Proofs.QuicCertExtsX86Boolean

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

open EthLib.Networking.Libp2p.Tls (Extension)

def Payload (a : Invocation os) (s : Cpu) (d : Target) (ext : Extension) : Prop :=
  ∃ i, Pending a s 671 d i ext.critical ∧
    Values s 4 (d.stop - ext.value.size) d.stop

def Decoded (a : Invocation os) (s t : Cpu) (d : Target) : Option Extension → Prop
  | none => Live a t 864
  | some ext => Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧ Payload a t d ext

theorem Decoded.before {u : Cpu} {o : Option Extension} (r : Decoded a t u d o)
    (change : Work os.profile a.b (bytes s.mem) (bytes t.mem)) : Decoded a s u d o := by
  cases o with
  | none => exact r
  | some ext => exact ⟨ChangedWithin.chain change r.1,r.2⟩

def payloadLog (b : Buffers) (h : Der.Header) :=
  if h.tag = 4 then dataTagLog b ++ dataStopLog b else dataTagLog b

theorem payloadBound (b : Buffers) (h : Der.Header) : (payloadLog b h).length ≤ 4 := by
  have tag : (dataTagLog b).length = 2 := rfl
  have stop : (dataStopLog b).length = 2 := rfl
  unfold payloadLog
  split
  · rw [List.length_append];omega
  · omega

variable {base p : Nat} {x : Input} {o : Der.Value}

theorem payload (e : Loaded load a) {h : Der.Header}
    (c : Pending a s 652 d i critical)
    (fields : Values s h.tag.toNat (base+h.start) (base+h.stop))
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop) (small : x.size ≤ 2048)
    (pick : next x p = some h) (o : Der.Value) :
    ∃ t, Runs a (payloadLog a.b h) s t ∧ Scoped os.profile a.b (payloadLog a.b h) ∧
      Decoded a s t d (if h.tag = 4 ∧ h.stop = x.size then
        some ⟨o.content,critical,(h.value x).content⟩ else none) := by
  obtain ⟨u,tag,ready,k,eq,vals⟩ := dataTag e c.ready fields (h.tag ≠ 4) (tagNe _ 4)
  unfold payloadLog
  by_cases good : h.tag = 4
  · rw [if_pos good]
    rw [if_neg (fun ne => ne good)] at ready
    have mid := c.unchanged e k ready eq
    obtain ⟨_,_,lo,hi⟩ := next_bounds small pick
    have fit := w.within.stop
    have check : (BitVec.ofNat 64 (base+h.stop) ≠ BitVec.ofNat 64 d.stop) ↔ h.stop ≠ x.size := by
      rw [ne_eq,natWord (by omega) (by omega)];omega
    obtain ⟨t,last,r,kept,same,value⟩ := dataStop e ready vals mid.limit (h.stop ≠ x.size) check
    refine ⟨t,tag.append last,(dataTagScope e).append (dataStopScope e),?_⟩
    by_cases full : h.stop = x.size
    · rw [if_pos (And.intro good full)]
      rw [if_neg (fun ne => ne full)] at r
      have delta : Work os.profile a.b (bytes s.mem) (bytes t.mem) := by rw [same,eq];exact ChangedWithin.refl _ _ _
      refine ⟨delta,i,mid.unchanged e kept r same,?_⟩
      change Values t 4 (d.stop-(h.value x).content.size) d.stop
      have sz := (sizes small pick).2
      have firstEq : d.stop-(h.value x).content.size = base+h.start := by omega
      rw [firstEq]
      rw [good,full,stop] at value
      exact value
    · rw [if_neg (fun both => full both.2)]
      rw [if_pos full] at r
      exact r.active
  · rw [if_neg good,if_neg (fun both => good both.1)]
    rw [if_pos good] at ready
    exact ⟨u,tag,dataTagScope e,ready.active⟩

end Quic.CertExts.X86_64
