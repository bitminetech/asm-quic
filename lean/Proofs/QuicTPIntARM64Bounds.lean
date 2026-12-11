import Expected.QuicTPIntARM64Bounds
import Proofs.QuicTPIntARM64Trace

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxHeartbeats 2500000

private theorem copyCount (base : Word) (stage : Fin 3) (src dst : Word) (n : Nat) :
    (copyEvents base stage src dst n).length = 4*n := by
  induction n generalizing src dst with
  | zero => rfl
  | succ n ih => simp only [copyEvents, List.cons_append, List.nil_append, List.length_cons, ih]; omega

private theorem publishCount (base src dst : Word) (wide : Bool) (n : Nat) :
    (publicationEvents base src dst wide n).length ≤ 6*n+(if wide then 4 else 2) := by
  rw [publicationEvents]
  by_cases step : publishWidth wide ≤ n
  · rw [if_pos step, List.length_append]
    have tail := publishCount base (copyAt src (publishWidth wide))
      (copyAt dst (publishWidth wide)) wide (n-publishWidth wide)
    cases wide <;> simp [publishWidth] at * <;> omega
  · rw [if_neg step]
    cases wide
    · simp
    · have tail := publishCount base src dst false n
      simpa using (show (publicationEvents base src dst false n).length + 2 ≤ 6*n+4 by
        simp at tail
        omega)
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

private theorem vlenCount (p : Program) (n : Nat) (s t : State) (trace : List Quic.Vlen.ARM64.Observation)
    (h : Quic.Vlen.ARM64.run p n s = some (t, trace)) : trace.length ≤ 2*n := by
  induction n generalizing s t trace with
  | zero =>
    have eq := Option.some.inj h
    have empty : [] = trace := congrArg Prod.snd eq
    rw [← empty]
    decide
  | succ n ih =>
    simp only [Quic.Vlen.ARM64.run] at h
    split at h
    · rename_i active
      cases decode : p.fetchMem s.mem s.pc with
      | none => simp [decode] at h
      | some inst =>
        cases step : Quic.Vlen.ARM64.run p n (p.evalInst inst s) with
        | none => simp [decode,step] at h
        | some pair =>
          obtain ⟨r, rest⟩ := pair
          have size := ih _ _ _ step
          simp [decode,step] at h
          rw [← h.2, List.length_append]
          have first : (Quic.Vlen.ARM64.observe inst s).length ≤ 2 := by
            unfold Quic.Vlen.ARM64.observe
            cases inst <;> simp
          omega
    · contradiction

private theorem vputCount (p : Program) (n : Nat) (s t : State) (trace : List Quic.Vput.ARM64.Observation)
    (h : Quic.Vput.ARM64.run p n s = some (t, trace)) : trace.length ≤ 2*n := by
  induction n generalizing s t trace with
  | zero =>
    have eq := Option.some.inj h
    have empty : [] = trace := congrArg Prod.snd eq
    rw [← empty]
    decide
  | succ n ih =>
    simp only [Quic.Vput.ARM64.run] at h
    split at h
    · rename_i active
      cases decode : p.fetchMem s.mem s.pc with
      | none => simp [decode] at h
      | some inst =>
        cases step : Quic.Vput.ARM64.run p n (p.evalInst inst s) with
        | none => simp [decode,step] at h
        | some pair =>
          obtain ⟨r, rest⟩ := pair
          have size := ih _ _ _ step
          simp [decode,step] at h
          rw [← h.2, List.length_append]
          have first : (Quic.Vput.ARM64.observe inst s).length ≤ 2 := by
            unfold Quic.Vput.ARM64.observe
            cases inst <;> simp
          omega
    · contradiction

private theorem writerBound {base : Word} {stage : Fin 3} {s t : State}
    {wire : List UInt8} {o : StageObservation}
    (obs : StageObserved base stage s t wire o) : o.count ≤ 169 := by
  obtain ⟨i,r,_,ran,_,_,_,_,_,_,_,width,_,setup,copy⟩ := obs
  have lengths := Quic.Vput.ARM64.width_range (Quic.Vput.ARM64.value i)
  have small : wire.length ≤ 8 := by rw [← width]; rcases lengths with h | h | h | h <;> omega
  have fuel : Quic.Vput.ARM64.fuel i ≤ 62 := by
    unfold Quic.Vput.ARM64.fuel
    dsimp
    rcases lengths with h | h | h | h <;>
      (by_cases fits : Quic.Vput.fits (Quic.Vput.ARM64.value i) (Quic.Vput.ARM64.available i) = true <;>
        simp [h, fits])
  have count := vputCount _ _ _ _ _ ran
  unfold StageObservation.count
  rw [setup, copy, List.length_append, copyCount]
  simp only [writerTrace, copySetupTrace, List.length_cons, List.length_nil]
  omega

theorem bounds_equal : ObservationBoundExpected := by
  intro base s e o obs
  obtain ⟨v,u,a,b,c,d,f,g,h,t,exec,id,ln,val,pr,z,one,two,three⟩ := obs
  rcases exec with ⟨_,width,_,_,_,_,_,_,_,_,_,_,_,_,finish,_⟩
  have widthFuel : Quic.Vlen.ARM64.fuel v ≤ 14 := by
    unfold Quic.Vlen.ARM64.fuel
    dsimp
    repeat first | split | decide
  have widthSteps := vlenCount _ _ _ _ _ width
  have idSteps := writerBound id
  have lengthSteps := writerBound ln
  have valueSteps := writerBound val
  let wire := (idWire s e ++ lengthWire s e) ++ valueWire s e
  have ref := Quic.TPInt.reference_equal (UInt64.ofBitVec (s.mem.read64 (ptr s 0)))
    (UInt64.ofBitVec (s.mem.read64 (ptr s 1))) 0 e.idBound e.valueBound
  have wireBound : wire.length ≤ 17 := by simpa only [wire,idWire,lengthWire,valueWire,List.append_assoc] using ref.2.2.2.1
  have finishSteps : o.finish.length ≤ 120 := by
    split at finish
    · rw [finish.1]
      simp [capacityTrace, restoreTrace]
    · have ft : o.finish = capacityTrace base ++ publishSetupTrace base h ++
          publicationEvents base (stackBase s) (ptr s 3+8) true wire.length ++ restoreTrace base h := finish.1
      rw [ft, List.length_append, List.length_append, List.length_append]
      have count := publishCount base (stackBase s) (ptr s 3+8) true wire.length
      simp only [capacityTrace, publishSetupTrace, restoreTrace, List.length_cons, List.length_nil]
      simp only [if_true] at count
      omega
  unfold CallObservation.count
  rw [pr,z,one,two,three]
  simp only [prefixTrace, bridgeTrace, List.length_cons, List.length_nil]
  omega

end Quic.TPInt.ARM64
