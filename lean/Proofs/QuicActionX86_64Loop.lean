import Proofs.QuicActionX86_64Steps

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

variable {k : Registered.Public} {s t u : Cpu}

theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    Quic.Rd8.X86_64.allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem transFrame (a : preserved s t) (b : preserved t u) : preserved s u := by
  refine ⟨?_, b.2.trans a.2⟩
  let restore (v : Cpu) := { v with
    regs := { v.regs with rax := s.regs.rax, rcx := s.regs.rcx, r8 := s.regs.r8, r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, rsp := s.regs.rsp }
    rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle }
  exact (congrArg restore b.1).trans a.1

structure StoreAt (k : Registered.Public) (ptr : Address) : Prop where
  valid : (Region.mk ptr 8).Valid
  code : ∀ i < imageX86.length, ∀ j < 8, address k.entry i ≠ address ptr j
  stack : ∀ i j, i < 8 → j < 8 → address k.stack i ≠ address ptr j

theorem inList {os : OS} (g : Geometry os.profile imageX86 k) (n : Nat)
    (bound : n + 8 ≤ k.extent) : StoreAt k (address k.actions n) := by
  have h := subRegion (start := n) (size := 8) g.listValid bound (by decide)
  refine ⟨h.1, ?_, ?_⟩
  · intro i hi j hj eq
    exact g.listCode _ (h.2 _ (addressIn h.1 hj)) (eq ▸ addressIn g.codeValid hi)
  · intro i j hi hj eq
    have sz : os.profile.stack = 8 := by cases os <;> rfl
    have inside := addressIn g.stackValid (i := i) (by simpa [Registered.Public.stackRegion, sz])
    exact g.listStack _ (h.2 _ (addressIn h.1 hj)) (eq ▸ inside)

theorem inResult {os : OS} (g : Geometry os.profile imageX86 k) : StoreAt k k.output := by
  refine ⟨g.resultValid, ?_, ?_⟩
  · intro i hi j hj eq
    exact g.resultCode _ (addressIn g.resultValid hj) (eq ▸ addressIn g.codeValid hi)
  · intro i j hi hj eq
    have sz : os.profile.stack = 8 := by cases os <;> rfl
    have inside := addressIn g.stackValid (i := i) (by simpa [Registered.Public.stackRegion, sz])
    exact g.resultStack _ (addressIn g.resultValid hj) (eq ▸ inside)

theorem Ready.store (rd : Ready k s) {ptr : Address} (h : StoreAt k ptr) (v : Val) :
    Ready k {s with mem := s.mem.writeSize .q ptr v} := by
  refine ⟨rd.live, ?_, rd.stack, (Quic.Rd8.X86_64.output_preserves_return _ _ _ _ h.stack).trans rd.ret⟩
  intro i hi
  exact (Quic.Rd8.X86_64.writeOutput_frame _ _ _ _ (h.code i hi)).trans (rd.image i hi)

theorem clearLoop (sc : Scope k) (ptr : Address) (n : Nat) (rd : Ready k s)
    (bound : ptr.toNat + 8*n ≤ 2^64)
    (space : ∀ j < n, StoreAt k (address ptr (8*j)))
    (pc : s.rip = address k.entry (if n = 0 then 68 else 51))
    (pointer : s.regs.r11 = ptr) (remaining : s.regs.r9 = BitVec.ofNat 64 (8*n)) :
    ∃ t, Walk k (loopTrace k.entry ptr n) s t ∧ Ready k t ∧
      t.rip = address k.entry 68 ∧ t.mem.read = clear s.mem.read ptr (8*n) ∧
      t.regs.r8 = s.regs.r8 ∧ t.regs.rax = s.regs.rax ∧ t.regs.rdi = s.regs.rdi ∧
      t.regs.rdx = s.regs.rdx ∧ preserved s t := by
  induction n generalizing ptr s with
  | zero =>
    exact ⟨s, .done s, rd, pc, (clearZero _ _).symm, rfl,rfl,rfl,rfl,⟨rfl,rfl⟩⟩
  | succ n ih =>
    have h : StoreAt k ptr := by simpa [address0] using space 0 (Nat.zero_lt_succ n)
    have h' : StoreAt k s.regs.r11 := pointer.symm ▸ h
    let a := next51 k s
    let b := next58 k a
    let c := next62 k b
    let d := next66 k c
    have store := rd.store h' 0
    have ra : Ready k a := ⟨rd.live, store.image, rd.stack, store.ret⟩
    have rb : Ready k b := ⟨rd.live, store.image, rd.stack, store.ret⟩
    have rc : Ready k c := ⟨rd.live, store.image, rd.stack, store.ret⟩
    have rd' : Ready k d := ⟨rd.live, store.image, rd.stack, store.ret⟩
    have run := (((step51 sc rd pc).append (step58 sc ra rfl)).append
      (step62 sc rb rfl)).append (step66 sc rc rfl)
    rw [pointer] at run
    have small := ptr.isLt
    have bnd : (address ptr 8).toNat + 8*n ≤ 2^64 := by
      by_cases e : n = 0
      · subst n; have := (address ptr 8).isLt; omega
      rw [addressNat (by omega)]
      omega
    have stores : ∀ j < n, StoreAt k (address (address ptr 8) (8*j)) := by
      intro j hj
      rw [address_assoc, show 8 + 8*j = 8*(j+1) by omega]
      exact space (j+1) (by omega)
    have pc' : d.rip = address k.entry (if n = 0 then 68 else 51) := by
      change address k.entry (if (Flags.sub .q s.regs.r9 8 b.flags).zf then 68 else 51) = _
      rw [zeroFlag, remaining]
      have eq : BitVec.ofNat 64 (8*(n+1)) = 8#64 ↔ n = 0 := by
        rw [BitVec.toNat_eq, BitVec.toNat_ofNat]
        change (8*(n+1)) % 2^64 = 8 ↔ _
        omega
      simp [eq]
    have ptr' : d.regs.r11 = address ptr 8 := by
      change s.regs.r11 + 8#64 = _
      rw [pointer]; rfl
    have rem' : d.regs.r9 = BitVec.ofNat 64 (8*n) := by
      change s.regs.r9 - 8#64 = _
      rw [remaining, Nat.mul_succ, BitVec.ofNat_add]
      bv_omega
    obtain ⟨z, run', rz, pz, mz, r8, rax, rdi, rdx, frame⟩ :=
      ih _ rd' bnd stores pc' ptr' rem'
    refine ⟨z, run.append run', rz, pz, ?_, r8, rax, rdi, rdx, transFrame (s := s) (t := d) ⟨rfl,rfl⟩ frame⟩
    rw [mz]
    change clear (s.mem.writeSize .q s.regs.r11 0).read _ _ = _
    rw [pointer, wordEffect _ _ _ h.valid, Nat.mul_succ, Nat.add_comm (8*n)]
    exact clearStep _ _ _ (by omega)

end Quic.Action.X86_64
