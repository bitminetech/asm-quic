import Proofs.QuicCvPutARM64Run

import Proofs.QuicCvPutARM64Exec

namespace Quic.CvPut.ARM64
open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

theorem rangeNumber (k : Public) (i : Nat) (xs : List Site)
    (hi : i+xs.length ≤ 50 ∨ (54 ≤ i ∧ i+xs.length ≤ 58)) : Indices (numbered k i xs) := by
  induction xs generalizing i with
  | nil => simp [numbered,Indices]
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    intro row mem
    rw [numbered,List.mem_cons] at mem
    rcases mem with rfl | tail
    · change i < 58 ∧ (i < 50 ∨ 54 ≤ i)
      omega
    · exact ih (i+1) (by omega) _ tail

theorem block {k : Public} {p : Profile} {s : CPU} {t : CPU} {i : Nat} {xs : List Site}
    (g : Geometry p 232 k)
    (stack : p.stack = 0) (img : Image k.entry s.mem) (live : s.status = .Running)
    (bounds : i+xs.length ≤ 50 ∨ (54 ≤ i ∧ i+xs.length ≤ 58))
    (safe : xs.all (Site.safe 232 0 (decide (requiredSize ≤ k.capacity))) = true)
    (w : walk k.entry (numbered k i xs) s t) :
    Segment k.entry k.resume s (events k xs) t ∧
      Image k.entry t.mem ∧ t.status = .Running ∧ CoreFrame s t := by
  rw [← numbered_events k i xs]
  refine segmentOfPlan w (rangeNumber _ _ _ bounds) (fun j h => g.away (by omega : 4*j < 232)) img live ?_
  intro index event he a width write j hj off ho
  have mem : event ∈ (numbered k i xs).map Prod.snd := List.mem_map.mpr ⟨(index,event),he,rfl⟩
  rw [numbered_events] at mem
  rw [← stack] at safe
  obtain ⟨_,inside,_⟩ := (eventsSafe g safe _ mem).2.2.2 a width write
  have valid : (Region.mk a width).Valid := by
    have out := g.validOutput
    unfold Within at inside
    unfold Region.Valid at out ⊢
    exact Nat.le_trans inside.2 out
  have atByte := inside_offset valid hj
  have atOut : (outputRegion k).Contains (atOffset a j) :=
    ⟨Nat.le_trans inside.1 atByte.1,Nat.lt_of_lt_of_le atByte.2 inside.2⟩
  intro eq
  have code := g.validReads (codeRegion 232 k) (by simp [readLoans])
  exact g.separate _ (by simp [readLoans]) _ atOut (eq.symm ▸ inside_offset code ho)


theorem exitSteps {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s)
    (u : CPU) (ok : Bool)
    (pc : u.pc = site l.actualEntry (if ok then 54 else 56))
    (fr : CoreFrame s.cpu u)
    (img : Image l.actualEntry u.mem) (live : u.status = .Running) :
    let k := key l s
    ∃ t : CPU, Steps l.actualEntry (continuation l) u (events k (if ok then finish else reject))
      t ∧ t.status = .Running ∧ CoreFrame s.cpu t ∧ t.mem = u.mem ∧ t.pc = continuation l ∧
      reg t 0 = if ok then 0 else 1 := by
  let k := key l s
  have g : Geometry os.profile 232 k := e.geometry
  let t := (u.writeReg64 (.gpr 0) (if ok then 0 else 1)).setPC (continuation l)
  have lk : u.regs.regs 30#5 = continuation l := (fr.1 30 (by decide)).trans e.link
  have w : walk k.entry (numbered k (if ok then 54 else 56) (if ok then finish else reject)) u t := by
    cases ok <;> simp [site,atOffset] at pc <;>
      simp (config := {decide := true}) [walk,numbered,finish,reject,Site.atKey,scalar,observe,
        instructions,grantAt,reg,Quic.CvPut.ARM64.g,State.setPC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,site,atOffset,t,k,key,pc,lk]
  obtain ⟨seg,_,endLive,frame⟩ := block g (by cases os <;> rfl) img live (by cases ok <;> decide)
    (by cases ok <;> cases h : decide (requiredSize ≤ k.capacity) <;> decide) w
  have full := seg.appendTo (.returned _ rfl endLive)
  rw [List.append_nil] at full
  exact ⟨t,full,endLive,fr.trans frame,rfl,rfl,rfl⟩

theorem entryBlock {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s) :
    let k := key l s
    ∃ u, Segment k.entry k.resume s.cpu (events k gate) u ∧
      Image k.entry u.mem ∧ u.status = .Running ∧ CoreFrame s.cpu u ∧
      u.pc = site k.entry (if k.capacity < 154 then 56 else 3) ∧
      reg u 0 = k.role ∧ reg u 1 = k.hash ∧ reg u 2 = k.output ∧ u.mem = s.cpu.mem := by
  let k := key l s
  have g : Geometry os.profile 232 k := e.geometry
  obtain ⟨u,w,h⟩ := checkGate k s.cpu e.pc rfl rfl e.headerRead
  obtain ⟨seg,img,live,fr⟩ := block g (by cases os <;> rfl) e.image e.live (by decide)
    (by cases h : decide (requiredSize ≤ k.capacity) <;> decide) w
  exact ⟨u,seg,img,live,fr,h⟩

end Quic.CvPut.ARM64
