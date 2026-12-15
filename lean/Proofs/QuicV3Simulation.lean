import Expected.QuicV3Baseline
import Proofs.QuicV3Decode

namespace Quic.V3
open Quic.Baseline (Address)
open Quic.Slot.Registered (Obs)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

/-- Split on selectors only. Each block lists the addresses and widths
    observed at the actual instructions, including the final return. -/
structure Blocks where
  enter : List Obs
  empty : List Obs
  short : Nat → List Obs
  lead : Nat → List Obs
  more : Nat → List Obs
  store : Nat → List Obs
  finish : List Obs
  setupBound : enter.length ≤ 4
  failBound : empty.length ≤ 6
  shortBound : ∀ i, (short i).length ≤ 20
  leadBound : ∀ i, (lead i).length ≤ 16
  moreBound : ∀ i, (more i).length ≤ 8
  storeBound : ∀ j, (store j).length ≤ 8
  finishBound : finish.length ≤ 4

def copies (b : Blocks) (i : Nat) : Nat → List Obs
  | 0 => []
  | j+1 => copies b i j ++ b.more (i+(j+1))

def plan (b : Blocks) (stop : Nat) : Nat → Nat → List Nat → List Obs
  | 0, _, _ => b.finish
  | _+1, _, [] => b.empty
  | k+1, i, n::ns =>
      if i+n ≤ stop then
        (((b.lead i ++ copies b i (n-1)) ++ b.store (2-k)) ++ plan b stop k (i+n) ns)
      else b.short i

def trace (make : Args → Blocks) (a : Args) (tags : List Nat) :=
  (make a).enter ++ plan (make a) a.stop 3 a.first tags

theorem copiesBound (b : Blocks) (i j : Nat) : (copies b i j).length ≤ 8*j := by
  induction j with
  | zero => simp [copies]
  | succ j ih =>
    rw [copies,List.length_append]
    have := b.moreBound (i+(j+1))
    omega

variable {p : Profile} (m : Model p) (c : m.Call)

def result (k i : Nat) :=
  read k i (slice (bytesAt m c) (args m c).packet i (args m c).stop)

def After (prior : List Address) (k i : Nat) (t : m.State) :=
  match result m c k i with
  | .ok (vs,next) => vs.length = k ∧ next ≤ (args m c).stop ∧ m.status t = some 0 ∧
      Published (args m c) (m.word c t) (prior ++ vs ++ [BitVec.ofNat 64 next])
  | .error code => code = 2 ∧ m.status t = some 2

def widthAt (i : Nat) := span (bytesAt m c) (args m c).packet i
def field (i : Nat) := value (bytesAt m c) (args m c).packet i
def script (b : Blocks) (k i : Nat) :=
  plan b (args m c).stop k i (selectors (args m c) (bytesAt m c) k i)

def ReturnedWith (t : m.State) (n : Address) :=
  m.abi c t ∧ m.frame c t ∧ m.stop c t ∧ m.status t = some n

/-- Machine-specific cut points. The countdown includes the current field.
    Loop states preserve all earlier output words across the next store. -/
structure Simulation (b : Blocks) where
  ready : m.State → List Address → Nat → Nat → Prop
  copying : m.State → List Address → Nat → Nat → Nat → Prop
  refl : ∀ s, m.route c s [] s
  append : ∀ {s t u xs ys}, m.route c s xs t → m.route c t ys u → m.route c s (xs++ys) u
  progress : ∀ {s t es}, m.route c s es t → Prefix (m.advance c) (m.stop c) s t
  start : ∃ t, m.route c (m.initial c) b.enter t ∧ ready t [] 3 (args m c).first
  empty : ∀ {s vs k i}, ready s vs (k+1) i → i = (args m c).stop →
    ∃ t, m.route c s b.empty t ∧ ReturnedWith m c t 2
  short : ∀ {s vs k i}, ready s vs (k+1) i → i < (args m c).stop →
    (args m c).stop < i + widthAt m c i →
    ∃ t, m.route c s (b.short i) t ∧ ReturnedWith m c t 2
  lead : ∀ {s vs k i}, ready s vs (k+1) i → i + widthAt m c i ≤ (args m c).stop →
    ∃ t, m.route c s (b.lead i) t ∧ copying t vs k i 0
  more : ∀ {s vs k i j}, copying s vs k i j → j+1 < widthAt m c i →
    ∃ t, m.route c s (b.more (i+(j+1))) t ∧ copying t vs k i (j+1)
  store : ∀ {s vs k i}, copying s vs k i (widthAt m c i - 1) →
    ∃ t, m.route c s (b.store (2-k)) t ∧ ready t (vs ++ [field m c i]) k (i+widthAt m c i)
  finish : ∀ {s vs i}, ready s vs 0 i →
    ∃ t, m.route c s b.finish t ∧ ReturnedWith m c t 0 ∧
      Published (args m c) (m.word c t) (vs ++ [BitVec.ofNat 64 i])

variable {m c} {b : Blocks} (sim : Simulation m c b)
include sim

theorem Simulation.copy {s vs k i} (h : sim.copying s vs k i 0) (j : Nat)
    (lt : j < widthAt m c i) :
    ∃ t, m.route c s (copies b i j) t ∧ sim.copying t vs k i j := by
  induction j with
  | zero =>
    exact ⟨s,sim.refl s,h⟩
  | succ j ih =>
    obtain ⟨t,path,mid⟩ := ih (by omega)
    obtain ⟨u,step,last⟩ := sim.more mid lt
    exact ⟨u,sim.append path step,last⟩

theorem Simulation.fields {s vs k i} (h : sim.ready s vs k i) (hi : i ≤ (args m c).stop) :
    ∃ t, m.route c s (script m c b k i) t ∧ m.abi c t ∧ m.frame c t ∧ m.stop c t ∧
      After m c vs k i t ∧ (i+8*k ≤ (args m c).stop → m.status t = some 0) ∧
      (script m c b k i).length ≤ 80*k+4 := by
  induction k generalizing s vs i with
  | zero =>
    obtain ⟨t,path,⟨abi,frame,stop,status⟩,out⟩ := sim.finish h
    refine ⟨t,path,abi,frame,stop,?_,fun _ => status,b.finishBound⟩
    simp only [After,result,read,List.length_nil,List.append_nil]
    exact ⟨True.intro,hi,status,out⟩
  | succ k ih =>
    have bounds : 1 ≤ widthAt m c i ∧ widthAt m c i ≤ 8 := size _ _ _
    have cap : (args m c).stop < 2^64 := (m.data c).cap
    by_cases fits : i + widthAt m c i ≤ (args m c).stop
    · have reached : i < (args m c).stop := by omega
      obtain ⟨t,start,init⟩ := sim.lead h fits
      obtain ⟨u,loop,done⟩ := sim.copy init (widthAt m c i-1) (by omega)
      obtain ⟨v,store,next⟩ := sim.store done
      obtain ⟨w,tail,abi,frame,stop,out,enough,cost⟩ := ih next fits
      have eq : script m c b (k+1) i =
          ((b.lead i ++ copies b i (widthAt m c i-1)) ++ b.store (2-k)) ++
          script m c b k (i+widthAt m c i) := by
        unfold script
        rw [selectors,if_pos reached]
        change plan _ _ _ _ (widthAt m c i :: _) = _
        rw [plan,if_pos fits]
        rfl
      rw [eq]
      refine ⟨w,sim.append (sim.append (sim.append start loop) store) tail,
        abi,frame,stop,?_,fun ok => enough (by omega),?_⟩
      · have eqr : result m c (k+1) i = (result m c k (i+widthAt m c i)).map
            (fun (vs',next) => (field m c i :: vs',next)) :=
          read_one _ _ k i _ cap fits
        unfold After at out ⊢
        rw [eqr]
        cases hr : result m c k (i+widthAt m c i) with
        | error e => rw [hr] at out;exact out
        | ok pair =>
          rw [hr] at out
          obtain ⟨xs,n⟩ := pair
          obtain ⟨hl,hn,ok,written⟩ := out
          refine ⟨congrArg Nat.succ hl,hn,ok,?_⟩
          simpa only [List.append_assoc,List.singleton_append] using written
      · simp only [List.length_append]
        have := b.leadBound i
        have := b.storeBound (2-k)
        have := copiesBound b i (widthAt m c i-1)
        omega
    · have failure : result m c (k+1) i = .error 2 := read_short _ _ k i _ cap (by exact Nat.lt_of_not_ge fits)
      suffices ∃ t, m.route c s (script m c b (k+1) i) t ∧ ReturnedWith m c t 2 ∧
          (script m c b (k+1) i).length ≤ 20 by
        obtain ⟨t,path,⟨abi,frame,stop,status⟩,count⟩ := this
        refine ⟨t,path,abi,frame,stop,?_,by intro;omega,by omega⟩
        rw [After,failure]
        exact ⟨rfl,status⟩
      unfold script
      rw [selectors]
      by_cases reached : i < (args m c).stop
      · rw [if_pos reached]
        change ∃ t, m.route c s (plan _ _ _ _ (widthAt m c i :: _)) t ∧ _ ∧
          (plan _ _ _ _ (widthAt m c i :: _)).length ≤ _
        rw [plan,if_neg fits]
        obtain ⟨t,path,last⟩ := sim.short h reached (by omega)
        exact ⟨t,path,last,b.shortBound i⟩
      · rw [if_neg reached,plan]
        obtain ⟨t,path,last⟩ := sim.empty h (by omega)
        exact ⟨t,path,last,Nat.le_trans b.failBound (by decide)⟩

end Quic.V3
