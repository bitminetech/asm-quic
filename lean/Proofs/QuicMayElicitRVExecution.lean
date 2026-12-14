import Expected.QuicMayElicitRVBaseline
import Expected.QuicMayElicitRVExecution
import Proofs.QuicMayElicitRVRing
import Proofs.QuicMayElicitRVSuffix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {load : Load .linuxRV} {a : Args} {s : RAMMachine}

-- Little-endian byte reassembly as in QuicAssignIDsRISCV64Memory.
private theorem mappedBytes_of_word (f : LinuxMapping) (a : Address) (v : Word)
    (bytes : ∀ j < 8, f.byteAt (a + BitVec.ofNat 64 j) = (v >>> (8 * j)).setWidth 8) :
    mappedBytes f a 8 = v := by
  have data (j : Nat) (h : j < 8) :
      f.byteAt (a + BitVec.ofNat 64 j) = v.extractLsb' (8*j) 8 := by
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
    exact bytes j h
  change mappedBytes f a 8 = v
  simp only [mappedBytes, BitVec.add_assoc]
  have a0 : f.byteAt a = v.extractLsb' 0 8 := by simpa using data 0 (by decide)
  have a1 : f.byteAt (a+1#64) = v.extractLsb' 8 8 := data 1 (by decide)
  have a2 : f.byteAt (a+2#64) = v.extractLsb' 16 8 := data 2 (by decide)
  have a3 : f.byteAt (a+3#64) = v.extractLsb' 24 8 := data 3 (by decide)
  have a4 : f.byteAt (a+4#64) = v.extractLsb' 32 8 := data 4 (by decide)
  have a5 : f.byteAt (a+5#64) = v.extractLsb' 40 8 := data 5 (by decide)
  have a6 : f.byteAt (a+6#64) = v.extractLsb' 48 8 := data 6 (by decide)
  have a7 : f.byteAt (a+7#64) = v.extractLsb' 56 8 := data 7 (by decide)
  simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide, show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide, show 1#64 + 6#64 = 7#64 by decide,
    a0, a1, a2, a3, a4, a5, a6, a7]
  bv_normalize

private theorem confined (a : Args) : StackOnly a (afterRing a) := by
  intro i outside
  have other (r : RAMMachine) (k v : Address) (hk : k ∈ stackOffsets) :
      (patchWord r (dest a k) v).mem[i]? = r.mem[i]? :=
    patchWord_outside _ _ _ _ (outside k hk)
  simp (disch := decide) only [afterRing, saved, List.foldl, other]

private theorem stored (e : ExecutionEntry load a) (v : LiveView a s)
    (mem : s.mem = (afterRing a).mem) :
    let m : Resume := ⟨s, v.mapping, stack a⟩
    spill m 0 = a.conn ∧ spill m 8 = a.packet ∧ spill m 16 = a.space ∧
    spill m 24 = a.needs ∧ spill m 32 = a.out ∧ spill m 40 = ringWord a ∧ spill m 48 = a.ra := by
  have read (k x : Address) (hk : k ∈ stackOffsets)
      (h : ∀ i, i < 8 → (afterRing a).mem[(dest a k + BitVec.ofNat 64 i).toNat]? =
        some ((x >>> (8 * i)).setWidth 8)) :
      spill ⟨s, v.mapping, stack a⟩ k = x := by
    apply mappedBytes_of_word
    intro i hi
    rw [v.stackBytes k hk i hi, mem, h i hi]
    rfl
  have other (r : RAMMachine) (k l x : Address) (hk : k ∈ stackOffsets)
      (hl : l ∈ stackOffsets) (ne : k ≠ l) (i : Nat) (hi : i < 8) :
      (patchWord r (dest a l) x).mem[(dest a k + BitVec.ofNat 64 i).toNat]? =
        r.mem[(dest a k + BitVec.ofNat 64 i).toNat]? :=
    patchWord_outside _ _ _ _ (fun j hj => e.slotsApart k hk l hl ne i j hi hj)
  refine ⟨read _ _ (by decide) ?_, read _ _ (by decide) ?_, read _ _ (by decide) ?_,
    read _ _ (by decide) ?_, read _ _ (by decide) ?_, read _ _ (by decide) ?_, read _ _ (by decide) ?_⟩
  all_goals
    intro i hi
    simp (disch := first | assumption | decide) only
      [afterRing, saved, List.foldl, ↓patchWord_byte, other]

private theorem resume (e : ExecutionEntry load a) (v : LiveView a s)
    (frame : RingFrame a s) (mem : s.mem = (afterRing a).mem)
    (pc : s.regs.get? .PC = some (RVCall.pc + 4)) (sp : s.regs.get? .x2 = some (stack a)) :
    let m : Resume := ⟨s, v.mapping, stack a⟩
    SuffixEntry m (a.physical a.out) ∧ RingCutpoint (resumeInput m) (spill m 40) ∧
      resumeInput m = entryInput a ∧ spill m 48 = a.ra := by
  let m : Resume := ⟨s, v.mapping, stack a⟩
  obtain ⟨conn, packet, space, needs, out, ring, ra⟩ := stored e v mem
  have eq : resumeInput m = entryInput a := by
    simp (disch := simp [fields]) only [m, resumeInput, entryInput, conn, packet,
      space, needs, word, v.inputs]
  have addresses : readSites m = reads a := by
    simp only [m, readSites, reads, conn, packet, space, needs]
  refine ⟨?_, ?_, eq, ra⟩
  · refine ⟨⟨pc, sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v.image⟩, ?_, ?_, ?_, ?_, v.restore, ?_, v.epilogue⟩
    · exact (frame _ (by decide)).trans e.isa
    · exact (frame _ (by decide)).trans e.user
    · exact (frame _ (by decide)).trans e.supervisor
    · exact (frame _ (by decide)).trans e.machine
    · rw [addresses]; exact e.alignedReads
    · rw [addresses]; exact v.access
    · exact fun i lo hi => v.executable i lo (by omega)
    · rw [out]; exact e.alignedOut
    · exact e.aligned 48 (by decide)
    · rw [ra]; exact e.returnAligned
    · rw [out]; exact v.write
    · exact fun i lo hi => v.executable i (by omega) hi
  · rw [eq, ring]
    rfl

theorem fetched_execution : ExecutionExpected := by
  intro load a e
  obtain ⟨g⟩ := e.ram
  obtain ⟨c, u, ctx, r, start, branch, loaded, inputs, run, pc, sp, _, frame, mem, _⟩ :=
    fetched_ring load a e.toRingGrants g
  have stable : StackOnly a r := by
    intro i outside
    rw [mem]
    exact confined a i outside
  obtain ⟨v⟩ := e.platform r frame stable
  obtain ⟨entry, cut, eq, ra⟩ := resume e v frame mem pc sp
  obtain ⟨t, suffix, finalFrame, finalPC, finalRA, finalSP, status, wrote⟩ := fetched_suffix _ _ entry cut
  refine ⟨c, u, ctx, r, t, start, branch, loaded, inputs, run, suffix, ?_, ?_, ?_, status, ?_, ?_⟩
  · rw [finalPC, ra]
  · rw [finalRA, ra]
  · rw [finalSP]
    change some (a.sp - 64 + 64) = some a.sp
    rw [BitVec.sub_add_cancel]
  · intro q hq
    refine (finalFrame.1 q hq).trans (frame q ?_)
    intro bad
    apply hq
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at *
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [wrote, eq]
    exact wordMem (s := r) (t := afterRing a) _ _ mem

open Resources Contract

theorem trace_execution (e : ExecutionEntry load a) :
    ∃ c u r, (prefixSteps 8).run a.initial = .ok true c ∧
      (retireFetched RVCall.dispatch).run c = .ok true u ∧
      (Quic.RingFree.RISCV64.retireSteps 7).run u = .ok true r ∧
      prefixObs a ++ observedRing (ringArgs a u) ++ suffixObs r = planned .linuxRV (gateKey a) := by
  obtain ⟨g⟩ := e.ram
  obtain ⟨c, u, ctx, r, start, branch, loaded, inputs, run, pc, sp, _, frame, mem, _⟩ :=
    fetched_ring load a e.toRingGrants g
  have stable : StackOnly a r := by
    intro i outside
    rw [mem]
    exact confined a i outside
  obtain ⟨v⟩ := e.platform r frame stable
  obtain ⟨entry, cut, _, _⟩ := resume e v frame mem pc sp
  have head := prefix_trace a e.toPrefixEntry
  have tail := suffix_trace entry cut
  obtain ⟨conn, packet, space, needs, out, _, link⟩ := stored e v mem
  have same : resumeKey ⟨r, v.mapping, stack a⟩ = gateKey a := by
    rw [resumeKey, conn, packet, space, needs, out, link]
    rfl
  rw [same] at tail
  have ring : observedRing (ringArgs a u) =
      (ringRows .linuxRV).map (fun row =>
        some ((row.spans .linuxRV .ring).map (Span.event (gateKey a)))) := by
    obtain ⟨pcs, addresses⟩ := Quic.RingFree.RISCV64.observations ctx
    rw [← inputs, observedRing, pcs, addresses, inputs]
    rfl
  refine ⟨c, u, r, start, branch, run, ?_⟩
  change suffixObs r = _ at tail
  rw [head, ring, tail]
  rfl

end Quic.MayElicit.RVImage
