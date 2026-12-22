import Proofs.QuicInstallKeysARM64Resident
namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Direction} {done : List UInt8}


theorem wordRead (m : Memory) (p : Address) : m.read64 p = Quic.CrxTouches.Registered.read64 m.read8 p := by
  unfold Memory.read64 Quic.CrxTouches.Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  change i < 64 at hi
  simp only [Nat.sub_sub, show 8+8=16 by decide, show 8+16=24 by decide,
    show 8+24=32 by decide, show 8+32=40 by decide, show 8+40=48 by decide,
    show 8+48=56 by decide]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false]


theorem Ready.low (r : Ready base s t k done) : Quic.DeriveKeys.ARM64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.ARM64.bottom,r.sp,stack,BitVec.sub_sub];rfl

theorem Ready.addr (r : Ready base s t k done) :
    reg t 1 = atByte (record (pointers base s)) k.start := congrArg Quic.DeriveKeys.Args.dst r.params

theorem Ready.apart (r : Ready base s t k done) (e : Entry base s) (h : clear s a) :
    Quic.DeriveKeys.ARM64.clear t a := by
  refine ⟨?_,?_⟩
  · have f := h.1
    unfold Quic.DeriveKeys.ARM64.free
    unfold free at f
    rw [r.sp,stackNat e]
    have := e.room
    omega
  · change ¬within (reg t 1) 48 a
    rw [r.addr]
    exact fun w => h.2 (.inr (e.inputs.part k w))

theorem Ready.entry (r : Ready base s t k done) (e : Entry base s)
    (g : Grants os base s) (atPos : 272 + done.length = k.start) :
    Quic.DeriveKeys.ARM64.Entry (childPC base) t ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t := by
  obtain ⟨code,rd,wr,pad,rest⟩ := g.loaded t r.keep.perm r.cells r.sp k r.params
  refine ⟨⟨r.pc,r.live,?_,?_,g.codeEnd,code,fun i hi => r.apart e (g.codeFree _ hi),
    rd,wr,?_,?_,pad⟩,rest⟩
  · simpa [State.spAligned,r.sp] using e.innerAligned
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [r.low,r.params]
    exact e.inputs.call (by decide) _ _
  · rw [r.params]
    have b : k.start ≤ 320 := by cases k <;> decide
    exact r.progress.labels e.inputs (by omega) e.labels k

theorem Ready.visible {x y : State} {other} (r : Ready base s t k done)
    (q : Ready base x y k other) (pub : Public s x) :
    Quic.DeriveKeys.ARM64.Public t y := by
  obtain ⟨sp,c,i,l,h,_,v⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,c,i,l,h]
  rw [wordRead,wordRead] at v
  have roleEq : role (pointers base s) s.mem.read8 = role (pointers base x) x.mem.read8 := v
  have params := r.params
  unfold args at params
  rw [roleEq,same] at params
  have eq := params.trans q.params.symm
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.link.trans q.link.symm⟩
  rw [r.sp,q.sp,stack,stack,sp]

def more (base : Address) (s : State) := next (pointers base s) s.mem.read8

theorem Ready.finish (r : Ready base s t k done) (e : Entry base s)
    (atPos : 272 + done.length = k.start) {log}
    (run : Quic.DeriveKeys.ARM64.RunTo os (childPC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.DeriveKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    Returned base s u k (more base s done k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  change reg u 0 = reg t 1 + 48 at ret
  rw [r.addr] at ret
  rw [r.low,r.params] at post
  have space : reg u 21 = reg t 21 := regs 2
  have tx : reg u 23 = reg t 23 := regs 4
  refine ⟨⟨sp.trans r.sp,live,r.keep.trans keep,?_,?_,
    r.progress.append e.inputs (by decide) k atPos post⟩,
    ⟨space.trans r.space,tx.trans r.tx⟩,pc.trans r.link,ret⟩
  · intro i hi
    let a := offset (stack s) i
    have pos : a.toNat = s.sp.toNat-96+i := slotNat e hi
    have room := e.room
    have safe : Quic.DeriveKeys.ARM64.clear t a := by
      unfold Quic.DeriveKeys.ARM64.clear Quic.DeriveKeys.ARM64.free
      rw [r.sp,stackNat e,show Quic.DeriveKeys.ARM64.reg t 1 = _ from r.addr]
      refine ⟨.inr (by omega),?_⟩
      intro bad
      exact e.inputs.out.apart a (e.inputs.part k bad) (by
        unfold within
        rw [bottomNat e]
        omega)
    exact (cells _ safe).trans (r.slots i hi)
  · intro a ha
    exact (cells _ (r.apart e ha)).trans (r.cells a ha)

theorem pair {x y : State} {other} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Ready base s t k done) (q : Ready base x y k other)
    (a : 272 + done.length = k.start) (b : 272 + other.length = k.start) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧
      Returned base s u k (more base s done k) ∧ Returned base x v k (more base x other k) := by
  have l := r.entry e g a
  have m := q.entry f j b
  obtain ⟨log,⟨u,w,kw,cw⟩,⟨v,z,kz,cz⟩⟩ :=
    Quic.DeriveKeys.ARM64.equalSustained os (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e a w kw cw,q.finish f b z kz cz⟩

end Quic.InstallKeys.ARM64
