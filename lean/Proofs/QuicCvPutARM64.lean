import Proofs.QuicCvPutARM64Blocks

namespace Quic.CvPut.ARM64
open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem beginCopy {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s)
    (ok : requiredSize ≤ (key l s).capacity) :
    let k := key l s
    ∃ t : CPU, Segment k.entry k.resume s.cpu
      (events k (gate ++ common ++ (if k.server then serverPart else clientPart) ++ rest)) t ∧
      CoreFrame s.cpu t ∧ Copying k s.cpu.mem t 0 := by
  let k := key l s
  have g : Geometry os.profile 232 k := e.geometry
  have align : os.profile.stack = 0 := by cases os <;> rfl
  have go : decide (requiredSize ≤ k.capacity) = true := decide_eq_true ok
  obtain ⟨a,pre,img,live,fr,pc,ra,ha,oa,ma⟩ := entryBlock e
  rw [if_neg (show ¬ (key l s).capacity < 154 from Nat.not_lt.mpr ok)] at pc
  have role : ((firstMem a.mem k.output).read64 k.role != 0) = k.server := by
    rw [ma,rolePreserved]
    · rfl
    · intro j hj i hi
      rw [offset_add]
      exact Ne.symm (g.noOverlap ok (r := roleRegion k) (by simp [readLoans]) (by omega) hj)
  obtain ⟨b,w,pcb,hb,ob,mb⟩ := commonWalk k a pc oa ra role
    (by rw [ma]; exact e.roleRead) (by rw [ma]; exact e.wordWrite ok)
  obtain ⟨start,imgB,liveB,frB⟩ := block g align img live
    (by decide) (by rw [go]; decide +kernel) w
  obtain ⟨c,wc,pcc,hc,oc,mc,word⟩ := choiceWalk k b pcb
  have choose : Segment k.entry k.resume b (events k (if k.server then serverPart else clientPart)) c ∧
      Image k.entry c.mem ∧ c.status = .Running ∧ CoreFrame b c := by
    unfold choiceRows at wc
    split at wc
    · rename_i h
      rw [if_pos h]
      exact block g align imgB liveB (by decide) (by rw [go]; decide) wc
    · rename_i h
      rw [if_neg h]
      exact block g align imgB liveB (by decide) (by rw [go]; decide) wc
  obtain ⟨sel,imgC,liveC,frC⟩ := choose
  have perm : c.mem.perm = s.cpu.mem.perm := by rw [mc,mb,ma,firstMem,putPerm]
  obtain ⟨d,wd,pcd,hd,od,cnt,md⟩ := restWalk k c pcc (oc.trans ob) word
    (fun i hi => (writePermUnchanged perm _ _).trans (e.wordWrite ok i hi))
    ((writePermUnchanged perm _ _).trans (e.separatorWrite ok))
  obtain ⟨last,imgD,liveD,frD⟩ := block g align imgC liveC
    (by decide) (by rw [go]; decide) wd
  rw [mc,mb,ma] at md
  refine ⟨d,?_,fr.trans (frB.trans (frC.trans frD)),
    ⟨pcd,liveD,imgD,?_,od,?_,?_,?_,?_⟩⟩
  · simp only [events,List.map_append]
    exact ((pre.join start).join sel).join last
  · rw [hd,hc,hb,ha]
    simp [atOffset]
  · rw [cnt]; rfl
  · rw [md,part,show snapshot s.cpu.mem.read8 k.hash 0 = [] by rfl,List.append_nil]
    exact prefixWritten _ _ _
  · rw [md,lastPerm]
  · intro j hj
    rw [md]
    exact lastRead _ _ _ _ _ (e.hashRead j hj)

theorem runComplete {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s) :
    let k := key l s
    ∃ t : CPU, Steps l.actualEntry (continuation l) s.cpu (plan k) t ∧
      CoreFrame s.cpu t ∧ t.pc = k.resume ∧ t.status = .Running ∧
      t.mem.perm = s.cpu.mem.perm ∧ Answer k (reg t 0) s.cpu.mem.read8 t.mem.read8 := by
  let k := key l s
  have g : Geometry os.profile 232 k := e.geometry
  by_cases ok : requiredSize ≤ k.capacity
  · obtain ⟨u,start,fr,h⟩ := beginCopy e ok
    obtain ⟨v,copy,fc,last⟩ := copyRun g ok (e.hashWrite ok) 0 32 rfl h
    have data : Writes (atOffset k.output 8) (contentBytes k s.cpu.mem.read8) s.cpu.mem.read8 v.mem.read8 :=
      last.data
    obtain ⟨t,ret,live,ff,mem,pc,status⟩ := exitSteps e v true last.pc (fr.trans fc) last.img last.live
    refine ⟨t,?_,ff,pc,live,by rw [mem,last.perm],?_⟩
    · change Steps _ _ _ (plan k) _
      unfold plan path
      rw [if_pos (decide_eq_true ok)]
      have all := (start.join copy).appendTo ret
      simp only [events,List.map_append,List.append_assoc] at all ⊢
      exact all
    · unfold Answer
      rw [if_neg (Nat.not_lt.mpr ok)]
      refine ⟨status,?_⟩
      rw [mem]
      exact data
  · obtain ⟨a,pre,img,live,fr,pc,_,_,_,ma⟩ := entryBlock e
    rw [if_pos (show (key l s).capacity < 154 from Nat.lt_of_not_le ok)] at pc
    obtain ⟨t,ret,liveT,ff,mem,target,status⟩ := exitSteps e a false pc fr img live
    refine ⟨t,?_,ff,target,liveT,by rw [mem,ma],?_⟩
    · change Steps _ _ _ (plan k) _
      simp only [plan,path,decide_eq_true_eq,ok,if_false,events,List.map_append]
      exact pre.appendTo ret
    · unfold Answer
      rw [if_pos (Nat.lt_of_not_le ok)]
      refine ⟨status,?_⟩
      rw [mem,ma]

theorem verified (os : OS) : Baseline.Equal (requirements (machine os)) := by
  apply completed _ plan
  · intro l s e
    change State at s
    change Loaded os l s at e
    let k := key l s
    obtain ⟨t,steps,fr,pc,live,perm,out⟩ := runComplete e
    have frameOk : frame s {s with cpu := t} := ⟨fr.1,fr.2,perm,rfl,rfl⟩
    have stack : t.sp = s.cpu.sp := by
      have h := congrArg Arm64.State.sp fr.2
      exact h
    have bounds := planBounds (decide (requiredSize ≤ k.capacity)) k.server
    refine ⟨{s with cpu := t},⟨steps,rfl,rfl⟩,e.geometry,rfl,out,frameOk,⟨pc,live,stack,frameOk⟩,
      e.borrowed,?_,?_,?_⟩
    · have safe := bounds.1
      rw [← show os.profile.stack = 0 by cases os <;> rfl] at safe
      exact eventsSafe e.geometry safe
    · change (plan k).length ≤ workBound os.profile
      rw [plan,events,List.length_map,show workBound os.profile = 192 by cases os <;> rfl]
      exact bounds.2.1
    · intro event mem
      change event ∈ plan k at mem
      obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
      have allowedRow := List.all_eq_true.mp bounds.2.2 row h
      simp only [allowed,decide_eq_true_eq] at allowedRow
      refine ⟨Eq.trans (show (row.atKey k).width = row.width by
          cases row with | mk pc w op => cases op <;> rfl) allowedRow.1,
          row.pc / 4,allowedRow.2.2,?_⟩
      have hpc : (row.atKey k).pc = atOffset k.entry row.pc := by
        cases row with | mk pc w op => cases op <;> rfl
      rw [hpc,site,show 4 * (row.pc / 4) = row.pc by omega]
      rfl
  · intro l s es es' t t' a b
    change State at s t t'
    obtain ⟨aa,ea,oa⟩ := a
    obtain ⟨bb,eb,ob⟩ := b
    obtain ⟨eq,cpu⟩ := deterministic aa bb
    refine ⟨eq,?_⟩
    have size : t.extent = t'.extent := ea.trans eb.symm
    have outside : t.outside = t'.outside := oa.trans ob.symm
    cases t
    cases t'
    congr

theorem linux_equal : LinuxExpected := verified .linux
theorem macos_equal : MacosExpected := verified .macos
theorem windows_equal : WindowsExpected := verified .windows

end Quic.CvPut.ARM64
