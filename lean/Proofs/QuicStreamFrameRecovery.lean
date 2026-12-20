import Proofs.QuicStreamFramePublished

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamRead (address)

def refValue (q : Request) (fit : representable q) :=
  recovery q (plan q fit)

def Appended (b : Buffers) (fit : representable b.q) (m t : Bytes) :=
  ∀ i < 160, packetAt b (byteView t) i =
    AddRef.append (packetAt b (byteView m)) b.q.gate.referenceCount.toNat (refValue b.q fit) i

def RecordOnly (b : Buffers) (s t : Bytes) :=
  ∀ v : Address, ¬ b.record.Contains v → t v.toNat = s v.toNat

def PacketSame (b : Buffers) (s t : Bytes) :=
  ∀ v : Address, b.record.Contains v → t v.toNat = s v.toNat

structure RecoveryReady (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes) : Prop where
  wire : Emitted p b fit m t
  packet : PacketSame b m t

structure Recorded (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes) : Prop where
  wire : Emitted p b fit m t
  packet : Appended b fit m t

structure Marked (b : Buffers) (s t : Bytes) : Prop where
  recordOnly : RecordOnly b s t
  flags : ∀ i < 8, byteView t (address (b.packet+40) i) =
    AddRef.littleEndianByte (Elicit.mark b.q.gate.packetFlags.toBitVec) i
  other : ∀ v : Address, ¬ (Region.mk (b.packet+40) 8).Contains v → t v.toNat = s v.toNat

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m s t : Bytes}
    {saved slots : List (Nat × Address)}

theorem Geometry.recordStack (g : Geometry p b) : b.record.Disjoint (b.scratch p) :=
  fun v hit scratch => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v hit
    (submem (Geometry.scratchStack _ _) scratch)

theorem Geometry.recordWire (g : Geometry p b) : b.record.Disjoint b.wire :=
  (List.pairwise_cons.mp g.apart).1 _ (by simp)

theorem Geometry.flagRange (g : Geometry p b) : inside b.record (b.packet+40) 8 :=
  inside_offset g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)

theorem Geometry.usedRange (g : Geometry p b) : inside b.record (b.packet+48) 8 :=
  inside_offset g.record (d := 48) (w := 8) (by change 48+8 ≤ 160;decide) (by decide)

theorem Filling.recoveryReady (h : Filling p b fit m t saved slots (headerBytes b.q fit))
    (g : Geometry p b) : RecoveryReady p b fit m t :=
  ⟨h.emitted g,fun v hv => h.untouched g v (g.recordWire v hv) (g.recordStack v hv)⟩

theorem RecoveryReady.preserve (h : RecoveryReady p b fit m s) (g : Geometry p b)
    (same : ∀ v : Address, ¬ (b.scratch p).Contains v → t v.toNat = s v.toNat) :
    RecoveryReady p b fit m t :=
  ⟨h.wire.preserve g (fun v _ => same v),fun v hv =>
    (same v (g.recordStack v hv)).trans (h.packet v hv)⟩

theorem RecoveryReady.used (h : RecoveryReady p b fit m s) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt s (b.packet+48) = b.q.gate.referenceCount.toBitVec :=
  (sameWord g.record g.usedRange h.packet).trans
    ((source _ (subvalid g.record g.usedRange)).symm.trans fields.used)

theorem RecoveryReady.append (h : RecoveryReady p b fit m s) (g : Geometry p b)
    (write : Appended b fit s t) (frame : RecordOnly b s t) : Recorded p b fit m t := by
  refine ⟨h.wire.preserve g (fun v away _ => frame v away),?_⟩
  intro i hi
  have same : packetAt b (byteView s) i = packetAt b (byteView m) i :=
    congrArg UInt8.toBitVec (h.packet _ (g.recordHit hi))
  rw [write i hi]
  unfold AddRef.append
  rw [same]

theorem Recorded.preserve (h : Recorded p b fit m s) (g : Geometry p b)
    (same : ∀ v : Address, ¬ (b.scratch p).Contains v → t v.toNat = s v.toNat) :
    Recorded p b fit m t :=
  ⟨h.wire.preserve g (fun v _ => same v),fun i hi =>
    (congrArg UInt8.toBitVec (same _ (g.recordStack _ (g.recordHit hi)))).trans (h.packet i hi)⟩

theorem Recorded.flags (h : Recorded p b fit m s) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt s (b.packet+40) = b.q.gate.packetFlags.toBitVec := by
  refine Eq.trans ?_ ((source _ (subvalid g.record g.flagRange)).symm.trans fields.flags)
  apply sameWord (r := ⟨b.packet+40,8⟩) (subvalid g.record g.flagRange) (includes (Nat.le_refl 8))
  intro v live
  have pos : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  simp only [Region.Contains,pos] at live
  let i := v.toNat-b.packet.toNat
  have bound : 40 ≤ i ∧ i < 48 := by unfold i;omega
  have eq : (address b.packet i).toNat = v.toNat :=
    (offset_nat g.record (d := i) (w := 1) (by change i+1 ≤ 160;omega) (by decide)).trans
      (by change b.packet.toNat + i = _;unfold i;omega)
  have same := h.packet i (by omega)
  rw [AddRef.append,if_neg (by unfold AddRef.countOffset;omega),
    if_neg (by unfold AddRef.slotOffset AddRef.refsOffset AddRef.refSize;omega)] at same
  unfold packetAt byteView at same
  rw [eq] at same
  exact congrArg UInt8.ofBitVec same

theorem Recorded.mark (h : Recorded p b fit m s) (g : Geometry p b)
    (write : Marked b s t) : Published p b fit m t := by
  refine ⟨h.wire.preserve g (fun v away _ => write.recordOnly v away),?_⟩
  intro i hi
  simp only [Result.packet]
  by_cases flag : 40 ≤ i ∧ i < 48
  · rw [if_pos flag]
    have addr : address (b.packet+40) (i-40) = address b.packet i := by
      change address (address b.packet 40) _ = _
      rw [address_add,Nat.add_sub_of_le flag.1]
    rw [packetAt,← addr]
    exact write.flags _ (by omega)
  · rw [if_neg flag]
    have pos : (b.packet+40).toNat = b.packet.toNat+40 :=
      offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
    have loc : (address b.packet i).toNat = b.packet.toNat+i :=
      offset_nat g.record (d := i) (w := 1) hi (by decide)
    have miss : ¬ (Region.mk (b.packet+40) 8).Contains (address b.packet i) := by
      simp only [Region.Contains,pos,loc];omega
    exact (congrArg UInt8.toBitVec (write.other _ miss)).trans (h.packet i hi)

end Quic.StreamFrame.Registered
