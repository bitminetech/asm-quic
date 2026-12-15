import Proofs.QuicConnFindODCIDARM64Prepare

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 550000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

variable {u : State}


open Quic.Rd8.ARM64 (stableCell)

variable {os : OS} {l : Load os.profile} {x : Invocation}

private theorem wordByte (m : Memory) (p w : Word) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl



theorem publishResult {v : Word} {tr : Trace} (e : Entry os l x)
    (pre : Prefix (program l.actualEntry) (l.actualCall + 4) x.cpu tr s)
    (pub : Publish l.actualEntry (l.actualCall+4) x.cpu (buffers x.cpu) v s)
    (val : publicResult (key l x).path = (0,some v))
    (complete : trace os.profile (key l x) =
      join tr (endTrace os.profile l.actualEntry (buffers x.cpu) x.cpu.sp)) :
    (registered os).Run l x := by
  let b := buffers x.cpu
  have write : s.mem.canWrite (s.readReg64 (g 5)) 8 = true := by
    rw [pub.mem,pub.out]; exact e.writable
  have sep : ∀ i j, i < 252 → j < 8 → l.actualEntry + BitVec.ofNat 64 i ≠
      s.readReg64 (g 5) + BitVec.ofNat 64 j := by
    rw [pub.out]
    intro i j hi hj eq
    have layout := e.layout
    let code := Quic.Baseline.Region.mk l.actualEntry (image os.profile).length
    have hc : i < code.size := by simpa [code,codeSize] using hi
    have vc := layout.valid code (by simp [code])
    have vo := layout.valid b.outputRegion (by simp [b])
    exact addressApart b.outputRegion code vo vc (layout.separated code (by simp [code]))
      j i hj hc eq.symm
  have endRun := execSuccessReturn pub.ready write sep (pub.link.trans e.link)
  rw [pub.out] at endRun
  let t := (rwrite (stored s) 0 0).setPC (l.actualCall+4)
  have run : Fetched (program l.actualEntry) (l.actualCall+4) x.cpu
      (trace os.profile (key l x)) t := by
    rw [complete]
    have final := pre.thenFetched endRun
    have order : endTrace os.profile l.actualEntry b x.cpu.sp =
        eventsAt l.actualEntry [60,61,62] [⟨.write,b.output,8⟩] := by cases os <;> rfl
    rw [order]; exact final
  have memory : t.mem = x.cpu.mem.write64 b.output v := by
    change s.mem.write64 (s.readReg64 (g 5)) (s.readReg64 (g 12)) = _
    rw [pub.mem,pub.out,pub.value]
  have ans : (registered os).answer x = (0,some v) := by
    simp only [registered,key] at val ⊢
    rw [answer_path _ _ _ e.layout.table,val]
  have saved : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = x.cpu.regs.read j := by
    intro j high
    have neq : j ≠ 0#5 := by intro eq; subst j; revert high; decide
    simpa [t,stored,rwrite,State.setPC,State.setMem,State.advancePC,State.writeReg64,
      State.writeReg,g,RegFile.read,RegFile.write,neq] using pub.preserved j high
  refine ⟨⟨t,x.extents⟩,⟨rfl,run⟩,?_,?_,?_,?_⟩
  · change some (t.readReg64 (g 0)) = some (publicResult (key l x).path).1
    rw [val]; rfl
  · unfold Machine.Output
    rw [ans]
    refine ⟨memory,?_⟩
    intro j hj
    change some (t.mem.read8 (b.output + BitVec.ofNat 64 j)) = _
    rw [memory,wordByte _ _ _ _ hj]
  · intro a away
    change t.mem.read8 a = x.cpu.mem.read8 a
    rw [memory]
    simp only [Memory.read8,stableCell _ b.output a v away]
  · exact ⟨rfl,pub.stack,pub.ready.running,fun j high => saved j (by omega),saved 18 (by decide),
      pub.ambientEq⟩

theorem execute (e : Entry os l x) : (registered os).Run l x := by
  let b := buffers x.cpu
  let base := l.actualEntry
  let target := l.actualCall + 4
  by_cases short : reader.capacity x.cpu.mem b < 32
  · obtain ⟨t,run,status,rest⟩ := insufficient os l x e short
    refine ⟨t,run,?_,rest⟩
    simp only [registered,key,Read.path]
    rw [if_pos short]; exact status
  have room := Nat.le_of_not_lt short
  obtain ⟨a,path,h,f⟩ := checkSize e room
  by_cases bad : 20 < (reader.cid x.cpu.mem b.cid).size
  · have hp : reader.path x.cpu.mem b = .malformed := by
      simp [Read.path,short,bad]
    change Ready base target (if 20 < (reader.cid x.cpu.mem b.cid).size then 59 else 6) a at h
    rw [if_pos bad] at h
    obtain ⟨t,last,out⟩ := miss h f.toPreserves
    apply publishResult e (path.append last) out
    · simp only [key]
      rw [hp]; rfl
    · unfold key
      rw [hp]; cases os <;> rfl
  change Ready base target (if 20 < (reader.cid x.cpu.mem b.cid).size then 59 else 6) a at h
  rw [if_neg bad] at h
  obtain ⟨d,tr,ok⟩ := readTable e h f
  let count := reader.count x.cpu.mem b
  let cs := visits reader x.cpu.mem b 0 count
  have hp : reader.path x.cpu.mem b = .lookup cs := by
    rw [Read.path,if_neg short,if_neg bad,visits_initial _ _ _ e.layout.table]
  obtain ⟨t,tail,pub⟩ := (scan e room).execute 0 count d (Nat.zero_add count) ⟨ok,Nat.zero_add count⟩
  have start : Prefix (program base) target x.cpu (startTrace os.profile base b) d := by
    have run := path.append tr
    cases os <;> exact run
  apply publishResult e (start.append tail) pub
  · simp only [key]
    rw [hp]; rfl
  · unfold key
    rw [hp,traced]
    simp only [join,TraceAppend,List.append_assoc,base,b,cs]

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Machine.sound
  · intro l s h
    simp only [registered] at h ⊢
    refine certify os.profile (key l s) reader s.cpu.mem s.extents ?_ ?_
    · cases os <;> exact h.layout
    · simp only [key]
  · exact fun _ _ h => execute h
  · intro l s es fs t u left right
    obtain ⟨cpu,events⟩ := unique left.2 right.2
    have ext := left.1.trans right.1.symm
    change t.cpu = u.cpu at cpu
    change t.extents = u.extents at ext
    exact ⟨events,by cases t; cases u; cases cpu; cases ext; rfl⟩

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

#print axioms linux_equal

end Quic.ConnFindODCID.ARM64
