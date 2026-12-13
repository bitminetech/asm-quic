import Proofs.QuicDerIntGetX86_64Body

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def setupSites (p : Public) : List Nat :=
  if p.lengthOctet = 33 then [36, 37, 38, 39, 40, 41, 42, 43, 44]
  else [36, 37, 38, 39, 42, 43, 44]

def setupTrace (p : Public) : List Access :=
  (setupSites p).map (fun i => if i = 37 then writeAt p.entry 143 p.next 8 else event p.entry offsets[i]!)

private theorem subtractWords (n k : Nat) (bound : n < 2^64) (ordered : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  apply BitVec.eq_of_toNat_eq
  have kmax : k < 2^64 := by omega
  have ord : BitVec.ofNat 64 k ≤ BitVec.ofNat 64 n := BitVec.le_def.mpr (by
    simpa [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt kmax] using ordered)
  rw [BitVec.toNat_sub_of_le ord]
  simp [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt kmax, Nat.mod_eq_of_lt (by omega : n-k < 2^64)]

private theorem maskQ (a : Address) : a &&& Size.q.mask = a := BitVec.and_allOnes

theorem setup {os : OS} {l : Load os.profile} {g : Guest} {s : Cpu}
    (h : Loaded os l g) (p := key (os := os) l g.cpu)
    (same : p = key (os := os) l g.cpu := by rfl)
    (sgn : Bool) (accepted : path p = .accepted sgn)
    (inv : PrefixResult p g.cpu s) (mem : s.mem = g.cpu.mem)
    (stk : s.regs.rsp = g.cpu.regs.rsp) (live : s.ms = none) :
    ∃ t, Executes p.entry (setupTrace p) s t ∧ Frame s t ∧
      t.ms = none ∧ ZeroState p g.cpu.mem 0 t := by
  subst p
  let p := key (os := os) l g.cpu
  change path p = .accepted sgn at accepted
  change PrefixResult p g.cpu s at inv
  change s.regs.rsp = p.stack at stk
  have pc : s.rip = address p.entry 138 := by simpa [accepted, StopPC] using inv.pc
  have start := inv.start sgn accepted
  have width := inv.width sgn accepted
  have src := inv.input sgn accepted
  have dest := inv.magnitude
  have next := inv.next
  obtain ⟨cap, _, _, countBound, _, _, _⟩ := path_accept p sgn accepted
  have fit := Nat.le_trans cap h.geometry.declaredNext
  have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
  have frame := writeOutputFrame h fit 0 (by omega)
  have img' : HasImage p.entry (s.mem.writeSize .q p.next (BitVec.ofNat 64 p.endOffset)) := by
    rw [mem]
    exact frame.image h
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [mem, stk, show p.stack = g.cpu.regs.rsp from rfl, h.returnWord]
    exact h.canonicalReturn
  have ret' : canonical ((s.mem.writeSize .q p.next (BitVec.ofNat 64 p.endOffset)).readSize .q s.regs.rsp) = true := by
    rw [mem, stk, show p.stack = g.cpu.regs.rsp from rfl]
    change canonical ((writtenMem p g.cpu.mem 0).readSize .q g.cpu.regs.rsp) = true
    rw [frame.stack h]
    exact h.canonicalReturn
  have off : BitVec.ofNat 64 p.start + BitVec.ofNat 64 p.lengthOctet + 2#64 =
      BitVec.ofNat 64 p.endOffset := by
    rw [Public.endOffset, Nat.add_right_comm p.start 2 p.lengthOctet]
    simp [BitVec.ofNat_add]
  have lenBound : p.lengthOctet < 2^64 := Nat.lt_trans (p.octet 1).toNat_lt (by decide)
  have wnat : (BitVec.ofNat 64 p.lengthOctet).toNat = p.lengthOctet := by simp [Nat.mod_eq_of_lt lenBound]
  have zword : 32#64 - BitVec.ofNat 64 p.copyCount = BitVec.ofNat 64 p.zeroCount :=
    subtractWords 32 p.copyCount (by decide) countBound
  by_cases padded : p.lengthOctet = 33
  · rw [padded] at off
    have count : p.copyCount = 32 := by simp [Public.copyCount, Public.skip, padded]
    have zero : p.zeroCount = 0 := by simp [Public.zeroCount, count]
    have src' : address p.input (p.start + 2) + 1#64 = address p.input p.copyOffset := by
      change address (address p.input (p.start + 2)) 1 = _
      rw [address_add]
      simp [Public.copyOffset, Public.skip, padded]
    have ready : BlockReady p.entry (setupSites p) s := by
      simp [setupSites, padded, BlockReady, scalar, atPC, write, arithmetic, unary, reg, branch, store,
        Regs.get, Regs.set, cmp, offset, offsets, encodings, pc, start, width, next, off, img, img', ret, ret',
        wnat, maskQ]
      all_goals first | exact img' | exact ret'
    obtain ⟨run, fr, finalLive⟩ := blockExec ready live (codeCanonical h)
    have obs : blockTrace p.entry (setupSites p) s = setupTrace p := by
      simp [setupSites, setupTrace, padded, blockTrace, observation, scalar, atPC, write, unary, arithmetic,
        reg, cmp, branch, store, encodings, inst, offsets, observe, Ea.addr, Ea.offset, Scale.toVal,
        Regs.get, Regs.set, pc, width, next, wnat, event, writeAt]
    rw [obs] at run
    refine ⟨_, run, fr, finalLive, ?_⟩
    change ZeroState p g.cpu.mem 0 (along p.entry (setupSites p) s)
    constructor <;>
      simp [setupSites, padded, along, scalar, atPC, write, arithmetic, unary, reg, cmp, branch, store,
        Regs.get, Regs.set, start, width, next, stk, src, src', dest, zero, count, off, mem, writtenMem,
        nextMem, maskQ]
  · have count : p.copyCount = p.lengthOctet := by simp [Public.copyCount, Public.skip, padded]
    rw [count] at zword
    have src' : address p.input (p.start + 2) = address p.input p.copyOffset := by
      simp [Public.copyOffset, Public.skip, padded]
    have ready : BlockReady p.entry (setupSites p) s := by
      simp [setupSites, padded, BlockReady, scalar, atPC, write, arithmetic, unary, reg, cmp, branch, store,
        Regs.get, Regs.set, offset, offsets, encodings, pc, start, width, next, off, img, img', ret, ret',
        wnat, maskQ]
    obtain ⟨run, fr, finalLive⟩ := blockExec ready live (codeCanonical h)
    have obs : blockTrace p.entry (setupSites p) s = setupTrace p := by
      simp [setupSites, setupTrace, padded, blockTrace, observation, scalar, atPC, write, unary, arithmetic,
        reg, cmp, branch, store, encodings, inst, offsets, observe, Ea.addr, Ea.offset, Scale.toVal,
        Regs.get, Regs.set, pc, width, next, wnat, event, writeAt]
    rw [obs] at run
    refine ⟨_, run, fr, finalLive, ?_⟩
    change ZeroState p g.cpu.mem 0 (along p.entry (setupSites p) s)
    have test : (32 = p.lengthOctet) ↔ ¬ 0 < p.zeroCount := by
      simp only [Public.zeroCount, count]
      omega
    constructor <;>
      simp [setupSites, padded, along, scalar, atPC, write, arithmetic, unary, reg, cmp, branch, store,
        Regs.get, Regs.set, start, width, next, stk, src, src', dest, count, zword, off, mem, writtenMem,
        nextMem, maskQ, wnat, test]
    by_cases guard : 0 < p.zeroCount
    · simp [guard, show p.zeroCount ≠ 0 by omega]
    · simp [guard, show p.zeroCount = 0 by omega]

end Quic.DerIntGet.X86_64
