import Proofs.QuicV2X86_64Finish
import Proofs.QuicV2Baseline

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.TPInt.X86_64 (read_write_word)

variable {os : OS} {a : Call os} {s t : Cpu} {k : Public}

def Matches (a : Call os) (x : Val) (m : Mem) :=
  match result a.bytes with
  | .error code => code = 2 ∧ x = 2 ∧ Frame a.key a.s.mem m 0 ∧
    ∀ j < 24, m.read (relativeAddress a.key.out j) = a.s.mem.read (relativeAddress a.key.out j)
  | .ok v => x = 0 ∧ Frame a.key a.s.mem m 24 ∧
    m.readSize .q a.key.out = BitVec.ofNat 64 v.2.1 ∧
    m.readSize .q (a.key.out+8) = BitVec.ofNat 64 v.2.2 ∧
    m.readSize .q (a.key.out+16) = BitVec.ofNat 64 v.1

structure Exit (a : Call os) (s : Cpu) : Prop where
  pc : s.rip = a.key.base+204
  sp : s.regs.rsp = fp a.key+8
  live : s.ms = none
  stable : ambient s = ambient a.s
  image : Image a.key.base s
  ret : s.mem.readSize .q a.key.stack = a.key.resume
  regs : ∀ off v, (off,v) ∈ savedWords a.s →
    s.mem.readSize .q (relativeAddress (fp a.key) off) = v
  effect : Matches a s.regs.rax s.mem

theorem errExit (w : Work a s.mem) (bad : result a.bytes = .error 2)
    (pc : s.rip = a.key.base+204) (sp : s.regs.rsp = fp a.key+8)
    (live : s.ms = none) (stable : ambient s = ambient a.s) (err : s.regs.rax = 2) :
    Exit a s := by
  refine ⟨pc,sp,live,stable,w.body,w.link,w.restore,?_⟩
  rw [Matches,bad]
  exact ⟨rfl,err,fun p h _ => w.outside p h,fun i hi =>
    w.outside _ (fun j hj => a.grants.outFrame i hi j (by omega))⟩

theorem badRoute (w : Work a s.mem) (bad : result a.bytes = .error 2)
    (pc : s.rip = a.key.base+169) (sp : s.regs.rsp = fp a.key+8)
    (live : s.ms = none) (stable : ambient s = ambient a.s) :
    ∃ t, Route a.key.base s (events (badRows a.key)) [] t ∧ Exit a t := by
  obtain ⟨path,_,running,same⟩ := segment (badWalk a.key s pc) (badSafe a.grants) w.body live a.code
  exact ⟨_,path,errExit (s := badCpu a.key s) w bad rfl sp running (same.trans stable) rfl⟩

def publishWords (m : Mem) (p x y n : Val) :=
  ((m.writeSize .q p x).writeSize .q (p+8) y).writeSize .q (p+16) n

theorem publishOutside (m : Mem) (p x y n q : Val) (far : ∀ i < 24, q ≠ relativeAddress p i) :
    (publishWords m p x y n).read q = m.read q := by
  have same (i : Nat) (hi : i ≤ 16) (m : Mem) (v : Val) :
      (m.writeSize .q (relativeAddress p i) v).read q = m.read q := by
    apply writeOther
    intro j hj
    change j < 8 at hj
    rw [shift]
    exact far _ (by omega)
  exact (same 16 (by decide) _ _).trans ((same 8 (by decide) _ _).trans
    (writeOther _ _ _ _ 8 (fun i hi => far i (by omega))))

theorem publishReads (m : Mem) (p x y n : Val) :
    (publishWords m p x y n).readSize .q p = x ∧
    (publishWords m p x y n).readSize .q (p+8) = y ∧
    (publishWords m p x y n).readSize .q (p+16) = n := by
  have zero : relativeAddress p 0 = p := by simp [relativeAddress]
  have a := readOther ((m.writeSize .q p x).writeSize .q (p+8) y) p 0 16 n (by decide) (by decide)
  have b := readOther (m.writeSize .q p x) p 0 8 y (by decide) (by decide)
  rw [zero] at a b
  exact ⟨a.trans (b.trans (read_write_word ..)),
    (readOther _ p 8 16 n (by decide) (by decide)).trans (read_write_word ..),read_write_word ..⟩

theorem goodRoute (w : Work a s.mem) (pc : s.rip = a.key.base+154) (sp : s.regs.rsp = fp a.key+8)
    (live : s.ms = none) (stable : ambient s = ambient a.s) (out : s.regs.r12 = a.key.out)
    (nonzero : nextCursor s ≠ 0) {x y n : Nat} (good : result a.bytes = .ok (n,x,y))
    (first : s.regs.r13 = BitVec.ofNat 64 x) (second : secondValue s = BitVec.ofNat 64 y)
    (used : nextCursor s - s.regs.rbx = BitVec.ofNat 64 n) :
    ∃ t, Route a.key.base s (events (goodRows a.key)) [] t ∧ Exit a t := by
  obtain ⟨path,img,running,same⟩ :=
    segment (goodWalk a.key s pc sp out nonzero) (goodSafe a.grants) w.body live a.code
  let t := goodCpu a.key s
  have mem : t.mem = publishWords s.mem a.key.out (BitVec.ofNat 64 x)
      (BitVec.ofNat 64 y) (BitVec.ofNat 64 n) := by
    change publish s = _
    rw [publish,out,first,second,used]
    rfl
  have keep (off : Nat) (h : off ≤ 144) :
      t.mem.readSize .q (relativeAddress (fp a.key) off) =
      s.mem.readSize .q (relativeAddress (fp a.key) off) := by
    rw [mem]
    apply Mem.readN_congr
    intro i hi
    apply publishOutside
    intro j hj
    change i < 8 at hi
    change relativeAddress (relativeAddress _ _) _ ≠ _
    rw [shift]
    exact Ne.symm (a.grants.outFrame j hj _ (by omega))
  refine ⟨t,path,rfl,sp,running,same.trans stable,img,?_,?_,?_⟩
  · have top : relativeAddress (fp a.key) 144 = a.key.stack := BitVec.sub_add_cancel ..
    exact (by simpa only [top] using keep 144 (by decide) : t.mem.readSize .q a.key.stack =
      s.mem.readSize .q a.key.stack).trans w.link
  · intro i v here
    apply Eq.trans _ (w.restore _ _ here)
    apply keep
    simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at here
    omega
  · rw [Matches,good,mem]
    exact ⟨rfl,fun p far outside => (publishOutside _ _ _ _ _ p outside).trans (w.outside p far),
      publishReads ..⟩

theorem witness (a : Call os)
    (path : Route a.key.base a.s (firstPlan a.key ++ restPlan a.key) (links a.key) s)
    (e : Exit a s) : ∃ t es, Registered.Witness (model os) a t es := by
  obtain ⟨ret,_,live,stable⟩ := segment (endWalk _ _ e.pc e.sp e.ret a.grants.resume)
    (endSafe a.grants) e.image e.live a.code
  have run : Route a.key.base a.s (plan a.key) (links a.key) (exitCpu a.key s) := by
    have run := path.append ret
    rw [List.append_nil] at run
    exact run
  refine ⟨exitCpu a.key s,plan a.key,⟨run.untilReturn a.grants.away,rfl⟩,run,rfl,?_,a.owned,
    ⟨stable.trans e.stable,live,rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have hi : Registered.limit os.profile = 272 := by cases os <;> rfl
    rw [hi]
    apply bound
    · change Quic.Vget.width _ _ _ ≤ 8
      unfold Quic.Vget.width
      split
      · decide
      · exact (Quic.Vget.width_bounds _).2
    · simp only [Call.key,originalKey,Registered.publicKey]
      split
      · exact (Quic.Vget.width_bounds _).2
      · decide
  · exact e.regs 136 a.s.regs.rbx (by simp [savedWords])
  · exact e.regs 128 a.s.regs.rbp (by simp [savedWords])
  · exact e.regs 120 a.s.regs.r12 (by simp [savedWords])
  · exact e.regs 112 a.s.regs.r13 (by simp [savedWords])
  · exact e.regs 104 a.s.regs.r14 (by simp [savedWords])
  · exact e.regs 96 a.s.regs.r15 (by simp [savedWords])
  · have effect := e.effect
    unfold Matches at effect
    simp only [Registered.Matches,model,Published]
    cases h : result a.bytes <;> rw [h] at effect <;> simp only [h,Option.some.injEq] <;> exact effect

end Quic.V2.X86_64
