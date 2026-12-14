import Proofs.QuicCvPutX86_64Run

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

theorem rangeNumber (k : Public) (i : Nat) (xs : List Site)
    (hi : i+xs.length ≤ 27 ∨ (32 ≤ i ∧ i+xs.length ≤ 36)) : Indices (numbered k i xs) := by
  induction xs generalizing i with
  | nil => simp [numbered,Indices]
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    intro row mem
    rw [numbered,List.mem_cons] at mem
    rcases mem with rfl | tail
    · change i < 36 ∧ (i < 27 ∨ 32 ≤ i)
      omega
    · exact ih (i+1) (by omega) _ tail

theorem block {k : Public} {p : Profile} {s : State} {t : Cpu} {i : Nat} {xs : List Site}
    (g : Geometry p 178 k) (can : CanonicalCode k.entry)
    (stack : p.stack = 8) (img : Image k.entry s) (live : s.cpu.ms = none)
    (bounds : i+xs.length ≤ 27 ∨ (32 ≤ i ∧ i+xs.length ≤ 36))
    (safe : xs.all (Site.safe 178 8 (decide (requiredSize ≤ k.capacity))) = true)
    (w : walk k.entry (numbered k i xs) s.cpu t) :
    Segment k.entry k.resume s (events k xs) {s with cpu := t} ∧
      Image k.entry {s with cpu := t} ∧ t.ms = none ∧ CoreFrame s.cpu t := by
  rw [← numbered_events k i xs]
  refine segmentOfPlan w (rangeNumber _ _ _ bounds) (fun _ h => g.away h) img live can ?_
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
  have code := g.validReads (codeRegion 178 k) (by simp [readLoans])
  exact g.separate _ (by simp [readLoans]) _ atOut (eq.symm ▸ inside_offset code ho)

def exitState (k : Public) (s : Cpu) (ok : Bool) : Cpu :=
  let u := if ok then logic s .d 0 else s
  {u with
    regs := {s.regs with rax := if ok then 0 else 1, rsp := atOffset k.sp 8}
    rip := k.resume}

theorem exitWalk (k : Public) (s : Cpu) (ok : Bool)
    (pc : s.rip = atOffset k.entry (if ok then 169 else 172))
    (sp : s.regs.rsp = k.sp)
    (link : s.mem.readSize .q k.sp = k.resume) (can : canonical k.resume = true) :
    walk k.entry (numbered k (if ok then 32 else 34) (if ok then finish else reject)) s
      (exitState k s ok) := by
  cases ok <;> simp (config := {decide := true}) [walk,numbered,finish,reject,Site.atKey,exitState,scalar,
    observe,selected,encodings,offsets,site,ReturnCanonical,pc,sp,link,can,logic,Cpu.undefBit,Oracle.draw,
    Regs.set,Regs.get,atOffset] <;> rfl

theorem exitSteps {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s)
    (u : Cpu) (ok : Bool)
    (pc : u.rip = atOffset l.actualEntry (if ok then 169 else 172))
    (sp : u.regs.rsp = s.cpu.regs.rsp)
    (link : u.mem.readSize .q s.cpu.regs.rsp = continuation l)
    (img : Image l.actualEntry {s with cpu := u}) (live : u.ms = none) :
    let k := key l s
    let t := exitState k u ok
    Steps l.actualEntry (continuation l) {s with cpu := u} (events k (if ok then finish else reject))
      {s with cpu := t} ∧ t.ms = none ∧ CoreFrame u t ∧ t.mem = u.mem ∧ t.rip = continuation l ∧
      t.regs.rsp = atOffset s.cpu.regs.rsp 8 ∧ t.regs.rax = if ok then 0 else 1 := by
  let k := key l s
  have g : Geometry os.profile 178 k := e.geometry
  obtain ⟨seg,_,endLive,frame⟩ := block (s := {s with cpu := u}) g e.canonicalCode
    (by cases os <;> rfl) img live (by cases ok <;> decide)
    (by cases ok <;> cases h : decide (requiredSize ≤ k.capacity) <;> decide)
    (exitWalk k u ok pc sp link e.returnCanonical)
  have full := seg.appendTo (.returned _ rfl endLive)
  rw [List.append_nil] at full
  refine ⟨full,endLive,frame,?_,rfl,rfl,rfl⟩
  cases ok <;> rfl

theorem entryBlock {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s) :
    let k := key l s
    let u := gateDone k s.cpu
    Segment k.entry k.resume s (events k gate) {s with cpu := u} ∧
    Image k.entry {s with cpu := u} ∧ u.ms = none ∧ CoreFrame s.cpu u := by
  let k := key l s
  have g : Geometry os.profile 178 k := e.geometry
  exact block (s := s) g e.canonicalCode (by cases os <;> rfl) e.image e.live
    (by decide) (by cases h : decide (requiredSize ≤ k.capacity) <;> decide)
    (checkGate k s.cpu e.pc rfl rfl)

theorem beginCopy {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s)
    (ok : requiredSize ≤ (key l s).capacity) :
    let k := key l s
    ∃ t : Cpu, Segment k.entry k.resume s
      (events k (gate ++ common ++ (if k.server then serverPart else clientPart) ++ rest))
        {s with cpu := t} ∧
      CoreFrame s.cpu t ∧ t.regs.rsp = s.cpu.regs.rsp ∧ Copying k s.cpu.mem {s with cpu := t} 0 := by
  let k := key l s
  have g : Geometry os.profile 178 k := e.geometry
  have align : os.profile.stack = 8 := by cases os <;> rfl
  have go : decide (requiredSize ≤ k.capacity) = true := decide_eq_true ok
  let a := gateDone k s.cpu
  let b := commonDone k a
  let c := choice k b
  let d := restDone k c
  obtain ⟨pre,img,live,fr⟩ := entryBlock e
  have pc : a.rip = atOffset k.entry 13 := if_neg (Nat.not_lt.mpr ok)
  have role : ((firstMem a.mem k.output).readSize .q k.role != 0) = k.server := by
    rw [rolePreserved]
    · rfl
    · intro j hj i hi
      rw [offset_add]
      exact Ne.symm (g.noOverlap ok (r := roleRegion k) (by simp [readLoans]) (by omega) hj)
  obtain ⟨start,imgB,liveB,frB⟩ := block (s := {s with cpu := a}) g e.canonicalCode align img live
    (by decide) (by rw [go]; decide +kernel) (commonWalk k a pc rfl rfl role)
  have choose : Segment k.entry k.resume {s with cpu := b}
      (events k (if k.server then serverPart else clientPart)) {s with cpu := c} ∧
      Image k.entry {s with cpu := c} ∧ c.ms = none ∧ CoreFrame b c := by
    have w : walk k.entry (choiceRows k) b c := choiceWalk k b rfl
    unfold choiceRows at w
    split at w
    · rename_i h
      rw [if_pos h]
      exact block (s := {s with cpu := b}) g e.canonicalCode align imgB liveB
        (by decide) (by rw [go]; decide) w
    · rename_i h
      rw [if_neg h]
      exact block (s := {s with cpu := b}) g e.canonicalCode align imgB liveB
        (by decide) (by rw [go]; decide) w
  obtain ⟨sel,imgC,liveC,frC⟩ := choose
  obtain ⟨last,imgD,liveD,frD⟩ := block (s := {s with cpu := c}) g e.canonicalCode align imgC liveC
    (by decide) (by rw [go]; decide) (restWalk k c rfl rfl rfl)
  refine ⟨d,?_,fr.trans (frB.trans (frC.trans frD)),rfl,
    ⟨rfl,liveD,imgD,rfl,rfl,rfl,?_⟩⟩
  · simp only [events,List.map_append]
    exact ((pre.join start).join sel).join last
  · have data := prefixWritten s.cpu.mem k.output k.server
    rw [part,show snapshot s.cpu.mem.read k.hash 0 = [] by rfl,List.append_nil]
    exact data

end Quic.CvPut.X86_64
