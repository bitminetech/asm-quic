import Proofs.QuicFrameAckARM64PairGrant
import Proofs.QuicV2ARM64FirstShort

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (subinside)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)
open Quic.V2.ARM64 (frameBase entryWire entryCount entryOut wireExtent savedRegisters words)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State} {wire : Wire}

theorem PairReady.fp (h : PairReady a s wire) :
    frameBase s = (stack os.profile a.b).base := by
  rw [frameBase,h.sp]
  cases os <;> rfl

theorem PairReady.framePart (h : PairReady a s wire) (e : Loaded l a)
    {off : Address} {n : Nat} (fit : off.toNat+n ≤ 144) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase s + off) n := by
  rw [h.fp]
  have size : V2.Registered.frameSize os.profile = 144 := by cases os <;> rfl
  have q := (PairCall.framePart (i := off.toNat) e.geometry (by rw [size];exact fit) pos).1
  simpa only [relativeAddress,BitVec.ofNat_toNat] using q

theorem PairReady.read (h : PairReady a s wire) (e : Loaded l a)
    {v : Address} {n : Nat} (hit : inside (a.b.scratch os.profile) v n) :
    s.mem.canRead v n = true :=
  h.frame.read e _ _ (.inr (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))))

theorem PairReady.write (h : PairReady a s wire) (e : Loaded l a)
    {v : Address} {n : Nat} (hit : inside (a.b.scratch os.profile) v n) :
    s.mem.canWrite v n = true :=
  Framed.write e h.frame _ _ (.inr (.inr (.inr hit)))

theorem PairReady.wireRead (h : PairReady a s wire) (e : Loaded l a)
    (i : Nat) (hi : i < 16) : s.mem.canRead (relativeAddress (entryWire s) i) 1 = true := by
  rw [h.input]
  exact h.read e (e.geometry.slot_part (i := i) (by omega) (by omega)).1

theorem savedOffset {r : BitVec 5} {off : Address} (mem : (r,off) ∈ savedRegisters) :
    off.toNat+8 ≤ 144 := by
  simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨_,rfl⟩ <;> decide

theorem pairBody (e : Loaded l a) (d : PairGrant l a) (h : PairReady a s wire) :
    Apart (a.b.child .pair) (4 * V2.ARM64.words.length) (frameBase s) 144 := by
  rw [h.fp]
  have size : (stack os.profile a.b).size = 144 := by cases os <;> rfl
  have sep := regionApart (c := (stack os.profile a.b).base) (m := (stack os.profile a.b).size) d.images.pair.valid
    (PairCall.stackValid e.geometry) (d.images.pair.stackSep e.geometry)
  rw [size] at sep
  rw [show V2.ARM64.imageBytes.length = 4 * V2.ARM64.words.length by decide +kernel] at sep
  exact sep

theorem pairEntry (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a)
    (h : PairReady a s wire) : V2.ARM64.FirstShortEntry (a.b.child .pair) s := by
  have g := e.geometry
  have size : (stack os.profile a.b).size = 144 := by cases os <;> rfl
  have fs : V2.Registered.frameSize os.profile = 144 := by cases os <;> rfl
  have al := PairCall.frameAlign g
  have a0 : os.profile.stack = 0 := by cases os <;> rfl
  have ds := regionApart (c := (stack os.profile a.b).base) (m := (stack os.profile a.b).size) d.images.single.valid
    (PairCall.stackValid g) (d.images.single.stackSep g)
  obtain ⟨wv,cv,_,ci,ws,cs,osf⟩ := PairCall.argumentRegions g wire
  rw [size,← h.fp] at ws cs osf ds
  rw [← h.fp,a0] at al
  have diff : a.b.child .pair - a.b.child .single = 57008 :=
    (PairCall.distances e.incoming.1 e.located e.link).2.2.trans (by cases os <;> rfl)
  have leaf : a.b.child .pair - 57008 = a.b.child .single := by bv_omega
  refine ⟨⟨h.pc,h.live,?_,?_,?_,?_⟩,al,by rw [leaf];exact z.image _ h.frame,
    by rw [leaf];exact z.code,(d.instructions ⟨13,by decide⟩).1,
    by rw [h.size,h.input];exact wv,by rw [h.capacity];exact cv,?_,
    by rw [leaf];exact ds,by rw [h.size,h.input];exact ws,
    by rw [h.capacity];exact cs,by rw [h.dest];exact osf,by rw [h.capacity];exact h.read e ci,
    fun i hi => h.wireRead e i (by omega),
    h.write e (h.framePart e (by decide) (by decide)),h.write e (h.framePart e (by decide) (by decide)),?_⟩
  · apply V2.ARM64.alignedNat
    rw [h.sp,childSP,a0]
    simpa using g.fp_aligned
  · intro i
    obtain ⟨aligned,exec,fetched⟩ := d.instructions i
    refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,?_⟩
    rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
    · rfl
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have bound : i.val < 57 := i.isLt
    exact (d.images.pair.fixed _ (offset_in d.images.pair.valid
      (a := a.b.child .pair) (w := 228) ⟨Nat.le_refl _,Nat.le_refl _⟩
      (show 4*i.val+j < 228 by omega))).notWritable
  · exact fun _ _ mem => h.write e (h.framePart e (savedOffset mem) (by decide))
  · exact fun i hi j hj => pairBody e d h i hi j (by omega)
  · rw [h.fp]
    exact PairCall.frameExtent (i := 112) (n := 16) g (by rw [fs];decide) (by decide) (by decide)
  · intro r off mem
    simp only [V2.ARM64.frameMemory,V2.ARM64.saveOrder,List.foldl_cons,List.foldl_nil]
    repeat' apply Quic.HeapAlloc.ARM64.readable_write64
    exact h.read e (h.framePart e (savedOffset mem) (by decide))

end Quic.FrameAck.ARM64
