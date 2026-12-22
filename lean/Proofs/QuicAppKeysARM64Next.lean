import Expected.QuicAppKeysARM64Invoke
import Proofs.QuicNextRxKeysARM64Equal
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


def Sustained (os : OS) (base : Address) (s : State) (log : Trace) :=
  ∃ out, RunTo os base s out log ∧ Retained s.mem out.mem ∧
    ∀ a, clear s a → out.mem.cells a = s.mem.cells a

theorem hpPathStable (e : Entry base s) (h : Returned base s t) :
    ∃ u, Path base t (hpLog base (reg s 19)) u ∧ Written base s u ∧
      reg u 0 = reg s 19+1944 ∧
      Post (bottom s) 1680 (pointers base s) s.mem.read8 u.mem.read8 ∧
      ∀ a, clear s a → u.mem.cells a = s.mem.cells a := by
  have code := h.image e
  have rd (i : Nat) (hi : i < 2) :
      t.mem.canRead (offset (reg t 19+1640) (8*i)) 8 = true := by
    rw [h.owner]
    exact h.keep.readable _ _ (e.hpRead i hi)
  have wr (i : Nat) (hi : i < 2) :
      t.mem.canWrite (offset (reg t 19+1928) (8*i)) 8 = true := by
    rw [h.owner,Quic.MessageHash.ARM64.writable h.keep]
    exact e.hpWrite i hi
  have rd0 : t.mem.canRead (reg t 19+1640) 8 = true := by simpa [offset] using rd 0 (by decide)
  have wr0 : t.mem.canWrite (reg t 19+1928) 8 = true := by simpa [offset] using wr 0 (by decide)
  let v23 := t
  have pc23 : v23.pc = base+92 := h.pc
  have p23 := one (s:=v23) (k:=23) code (by decide) pc23 h.live dec23 (op23_eq _ _)
  let v24 := op23 v23
  have pc24 : v24.pc = base+96 := by
    change v23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p24 := one (s:=v24) (k:=24) code (by decide) pc24 h.live dec24 (op24_eq _ _ (rd 1 (by decide)) rd0)
  let v25 := op24 v24
  have pc25 : v25.pc = base+100 := by
    change v24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have p25 := one (s:=v25) (k:=25) code (by decide) pc25 h.live dec25 (op25_eq _ _)
  let v26 := op25 v25
  have pc26 : v26.pc = base+104 := by
    change v25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have p26 := one (s:=v26) (k:=26) code (by decide) pc26 h.live dec26 (op26_eq _ _ (wr 1 (by decide)) wr0)
  let v27 := op26 v26
  have pc27 : v27.pc = base+108 := by
    change v26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  let u := op27 v27
  let a := hp (pointers base s)
  let b := atByte (dst (pointers base s)) 32
  have whereB : b = reg s 19+1928 := by
    change reg s 19+1896+32 = _
    rw [BitVec.add_assoc];rfl
  have effect : u.mem = putPair t.mem a b := by
    rw [whereB]
    change _ = putPair t.mem (reg s 19+1640) _
    rw [← h.owner];rfl
  have start : b.toNat = (dst (pointers base s)).toNat + 32 :=
    Quic.DeriveKeys.pos e.inputs.output.bound (by decide)
  have fit : b.toNat + 16 ≤ 2^64 := by
    have := e.inputs.output.bound
    omega
  have away (x : Address) (far : ¬within b 16 x) : u.mem.cells x = t.mem.cells x := by
    rw [effect]; exact pairAway _ _ _ fit _ far
  have part (x : Address) (w : within b 16 x) : within (dst (pointers base s)) 48 x := by
    unfold within at *
    omega
  have after : HasImage base v27.mem := by
    apply keptImage e
    intro x free sep
    exact (away _ (fun w => sep (part x w))).trans (h.cells x ⟨free,sep⟩)
  have p27 := one (s:=v27) (k:=27) after (by decide) pc27 h.live dec27 (op27_eq _ _)
  have path : Path base t (hpLog base (reg t 19)) u :=
    p23.trans (p24.trans (p25.trans (p26.trans p27)))
  rw [h.owner] at path
  refine ⟨u,path,⟨?_,?_,h.live,h.keep.trans path.keeps,after,?_⟩,h.result,?_,?_⟩
  · change v27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  · change t.sp+80 = _
    rw [h.sp,inner,stack,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · intro i hi
    refine (away _ ?_).trans (h.slots i hi)
    intro w
    exact slotBusy e hi ((off e).mpr (e.inputs.output.apart _ (part _ w)))
  · apply finish e.inputs h.progress
    · rw [effect]
      exact pairCopy t.mem a b
    · intro x far
      simp only [Memory.read8,away x far]

  · rintro x ⟨fr,sep⟩
    exact (away _ (fun w => sep (part x w))).trans (h.cells x ⟨fr,sep⟩)

theorem sustain (e : Entry base s) {x y} {b c : State}
    (head : Path base (saving base s 6) (rxLog base (reg s 19)) t)
    (rx : Update os base t b x) (middle : Path base b (txLog base) c)
    (tx : Call os base c u y) (h : Returned base s u) :
    Sustained os base s (trace base s.sp (reg s 19) x y) := by
  obtain ⟨w,path,ready,endPtr,post,cells⟩ := hpPathStable e h
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e ready
  refine ⟨out,?_,by rw [mem];exact ready.keep,by rw [mem];exact cells⟩
  refine ⟨t,b,c,u,(prefixPath e).trans head,rfl,rx,middle,rfl,tx,path.trans last,rfl,
    live,pc,sp,ret.trans endPtr,regs,?_⟩
  rw [mem];exact post

theorem equalSustained (os : OS) (base : Address) : ∀ s t,
    Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base s log ∧ Sustained os base t log := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := rxPath e
  obtain ⟨b,head',r'⟩ := rxPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := firstPairCall e f g j pub r r'
  obtain ⟨u,mid,q⟩ := txPath e h
  obtain ⟨v,mid',q'⟩ := txPath f h'
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := secondPairCall e f g j pub q q'
  refine ⟨_,sustain e head ca mid ia i,?_⟩
  rw [pub.1,pub.2.1]
  exact sustain f head' cb mid' ib i'

#print axioms equalSustained
end Quic.NextRxKeys.ARM64
