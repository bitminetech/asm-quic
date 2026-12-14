import Proofs.QuicCvPutX86_64Blocks

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem runComplete {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s) :
    let k := key l s
    ∃ t : Cpu, Steps l.actualEntry (continuation l) s (plan k) {s with cpu := t} ∧
      CoreFrame s.cpu t ∧ t.rip = k.resume ∧ t.ms = none ∧
      t.regs.rsp = atOffset k.sp 8 ∧ Answer k t.regs.rax s.cpu.mem.read t.mem.read := by
  let k := key l s
  have g : Geometry os.profile 178 k := e.geometry
  by_cases ok : requiredSize ≤ k.capacity
  · obtain ⟨u,start,fr,sp,h⟩ := beginCopy e ok
    obtain ⟨v,copy,fc,sv,last⟩ := copyRun g ok e.canonicalCode 0 32 rfl h
    have data : Writes (atOffset k.output 8) (contentBytes k s.cpu.mem.read) s.cpu.mem.read v.mem.read :=
      last.data
    obtain ⟨ret,live,ff,mem,pc,stack,status⟩ := exitSteps e v true last.pc (sv.trans sp)
      (preservedStack e ok data) last.img last.live
    refine ⟨exitState k v true,?_,fr.trans (fc.trans ff),pc,live,stack,?_⟩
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
  · obtain ⟨pre,img,live,fr⟩ := entryBlock e
    let a := gateDone k s.cpu
    have pc : a.rip = atOffset l.actualEntry 172 := if_pos (Nat.lt_of_not_le ok)
    obtain ⟨ret,liveT,ff,mem,target,stack,status⟩ :=
      exitSteps e a false pc rfl e.link img live
    refine ⟨exitState k a false,?_,fr.trans ff,target,liveT,stack,?_⟩
    · change Steps _ _ _ (plan k) _
      simp only [plan,path,decide_eq_true_eq,ok,if_false,events,List.map_append]
      exact pre.appendTo ret
    · unfold Answer
      rw [if_pos (Nat.lt_of_not_le ok)]
      refine ⟨status,?_⟩
      rw [mem]
      rfl

theorem verified (os : OS) : Baseline.Equal (requirements (machine os)) := by
  apply completed _ plan
  · intro l s e
    change State at s
    change Loaded os l s at e
    let k := key l s
    obtain ⟨t,steps,fr,pc,live,stack,out⟩ := runComplete e
    have frameOk : frame s {s with cpu := t} := ⟨fr.1,fr.2,rfl⟩
    have bounds := planBounds (decide (requiredSize ≤ k.capacity)) k.server
    refine ⟨{s with cpu := t},steps,e.geometry,rfl,out,frameOk,⟨pc,live,stack,frameOk⟩,
      e.borrowed,?_,?_,?_⟩
    · have safe := bounds.1
      rw [← show os.profile.stack = 8 by cases os <;> rfl] at safe
      exact eventsSafe e.geometry safe
    · change (plan k).length ≤ workBound os.profile
      rw [plan,events,List.length_map,show workBound os.profile = 208 by cases os <;> rfl]
      exact bounds.2.1
    · intro event mem
      change event ∈ plan k at mem
      obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
      have allowedRow := List.all_eq_true.mp bounds.2.2 row h
      simp only [allowed,decide_eq_true_eq] at allowedRow
      refine ⟨row.pc,allowedRow.1,?_,?_⟩
      · cases row with | mk pc w op => cases op <;> rfl
      · exact Eq.trans (show (row.atKey k).width = row.width by
          cases row with | mk pc w op => cases op <;> rfl) allowedRow.2
  · intro l s es es' t t' a b
    exact deterministic a b

theorem linux_equal : LinuxExpected := verified .linux
theorem macos_equal : MacosExpected := verified .macos
theorem windows_equal : WindowsExpected := verified .windows

end Quic.CvPut.X86_64
