import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86SelectFresh

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def freshStartLog (b : Buffers) (q : Quic.StreamOut.State) :=
  let job := freshJob b q
  let test := flowLog b q ++ wantLog b q ++ testNewFinLog b
  if job.fin then test ++ selectFreshLog b
  else if job.count = 0 then test ++ testNewCountLog b
  else test ++ testNewCountLog b ++ selectFreshLog b

theorem freshStartScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped os.profile a.b (freshStartLog a.b q) := by
  have head := ((flowScope e q).append (wantScope e q)).append (testNewFinScope e)
  simp only [freshStartLog]
  split
  · exact head.append (selectFreshScope e)
  split
  · exact head.append (testNewCountScope e)
  exact (head.append (testNewCountScope e)).append (selectFreshScope e)

theorem freshStartSame (b : Buffers) {u : Quic.StreamOut.State} (h : Same q u) :
    freshStartLog b q = freshStartLog b u := by
  simp only [freshStartLog,flowSame b h,(wantSame b h).1,(wantSame b h).2]

theorem freshStartLength (b : Buffers) (q : Quic.StreamOut.State) :
    (freshStartLog b q).length ≤ 33 := by
  have := flowLength b q
  have := wantLength b q
  have : (testNewFinLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have : (testNewCountLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have : (selectFreshLog b).length = 2 := rfl
  simp only [freshStartLog]
  split
  · simp only [List.length_append];omega
  split <;> simp only [List.length_append] <;> omega

theorem freshStart (e : Loaded l a) (src : DataAt a s 1057 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine os.profile a.b (freshStartLog a.b q) s t ∧
      if (freshJob a.b q).count = 0 ∧ (freshJob a.b q).fin = false then DataAt a t 1339 q
      else ∃ m, Selected a m q (freshJob a.b q) .fresh t ∧
        DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨u,p1,du,cu⟩ := flowControl e src prior
  obtain ⟨v,p2,dv,cv,fin⟩ := chooseFin e du prior cu
  obtain ⟨w,p3,mw,cw,fw⟩ := testNewFin e cv fin
  have head := (p1.append p2).append p3
  simp only [freshStartLog,freshJob]
  by_cases yes : wantFin a.b.q q = true
  · rw [if_pos yes] at cw ⊢
    obtain ⟨t,m,p4,sel,data⟩ := selectFresh e (dv.step cw.active mw) cw fw
    refine ⟨_,head.append p4,?_⟩
    rw [if_neg (fun h => Bool.noConfusion (yes.symm.trans h.2))]
    exact ⟨m,sel,data⟩
  rw [if_neg yes] at cw ⊢
  obtain ⟨y,p4,my,cy,fy⟩ := testNewCount e cw fw
  by_cases none : allowance a.b.q q = 0
  · rw [if_pos none] at cy ⊢
    refine ⟨_,head.append p4,?_⟩
    rw [if_pos ⟨none,Bool.eq_false_iff.mpr yes⟩]
    exact dv.step cy.active (my.trans mw)
  rw [if_neg none] at cy ⊢
  obtain ⟨t,m,p5,sel,data⟩ := selectFresh e (dv.step cy.active (my.trans mw)) cy fy
  refine ⟨_,(head.append p4).append p5,?_⟩
  rw [if_neg (fun h => none h.1)]
  exact ⟨m,sel,data⟩

end Quic.StreamOut.X86_64
