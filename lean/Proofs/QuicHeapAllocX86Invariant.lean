import Proofs.QuicHeapAllocX86Effect
import Proofs.QuicHeapAllocArithmetic

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

structure Context (p : Buffers) : Prop where
  leases : Leases p image.length 8
  canon : ∀ j ∈ sites, canonical (addr p.entry j) = true

structure Good (p : Buffers) (a : Invocation) (s : Cpu) (m : Bytes) : Prop where
  text : HasImage p.entry s.mem
  live : s.ms = none
  state : s.regs.rdi = p.state
  payload : s.regs.rdx = p.payload
  sp : s.regs.rsp = p.stack
  ret : s.mem.readSize .q p.stack = p.continuation
  saved : ∀ r, preserved r → s.regs.get r = a.initial.regs.get r
  mem : bytes s.mem = m

def Hold (p : Buffers) (a : Invocation) (phase : Phase) (m : Bytes) (s : Cpu) : Prop :=
  match phase with
  | .entry => a.initial = s ∧ bytes a.initial.mem = m
  | .sizing n top k => Good p a s m ∧ s.rip = addr p.entry 38 ∧
      s.regs.r8 = BitVec.ofNat 64 (blockBytes top) ∧ s.regs.rsi = BitVec.ofNat 64 (n+16) ∧
      s.regs.rcx = BitVec.ofNat 64 k ∧ s.regs.r10 = BitVec.ofNat 64 (blockBytes k)
  | .scan top want k => Good p a s m ∧ s.rip = addr p.entry 54 ∧
      s.regs.r8 = BitVec.ofNat 64 (blockBytes top) ∧ s.regs.r9 = BitVec.ofNat 64 want ∧
      s.regs.rcx = BitVec.ofNat 64 k ∧ s.regs.r10 = BitVec.ofNat 64 (blockBytes k)
  | .splitting start offset want k => Good p a s m ∧ s.rip = addr p.entry 126 ∧
      s.regs.r8 = p.state + BitVec.ofNat 64 start ∧ s.regs.r11 = BitVec.ofNat 64 offset ∧
      s.regs.rsi = p.state + BitVec.ofNat 64 (start+offset) ∧ s.regs.r9 = BitVec.ofNat 64 want ∧
      s.regs.rcx = BitVec.ofNat 64 k ∧ s.regs.r10 = BitVec.ofNat 64 (blockBytes k)
  | .empty => Good p a s m ∧ s.rip = addr p.entry 218
  | .publish value => Good p a s m ∧ s.rip = addr p.entry 220 ∧ s.regs.rsi = BitVec.ofNat 64 value
  | .returned => s.rip = p.continuation ∧ s.regs.rax = 0 ∧ s.regs.rsp = p.stack + 8 ∧ s.ms = none ∧
      (∀ r, preserved r → s.regs.get r = a.initial.regs.get r) ∧ bytes s.mem = m

theorem Good.initial (entry : LoadedEntry l a) :
    Good (buffers l.actualEntry a) a a.initial (bytes a.initial.mem) :=
  ⟨entry.image,entry.live,rfl,rfl,rfl,rfl,fun _ _ => rfl,rfl⟩

theorem Good.read (g : Good p a s m) (c : Context p) {d : Nat} (fit : d+8 ≤ p.extent) :
    s.mem.readSize .q (p.state + BitVec.ofNat 64 d) = BitVec.ofNat 64 (packed p m d) := by
  have bound := fits_top c.leases (Or.inl (stateFits c.leases fit (by decide)))
  have pos : (p.state + BitVec.ofNat 64 d).toNat = p.state.toNat + d :=
    offset_nat (c.leases.valid p.stateRegion (by simp)) fit (by decide)
  have value := le8 s.mem _ bound
  rw [pos] at value
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readBound _ _ _),← value,← g.mem]
  simp [packed,readLE,stateBytes,Nat.add_assoc]

theorem writeWord (m : Mem) (x : Val) (n : Nat) (fit : x.toNat+8 ≤ 2^64) :
    bytes (m.writeSize .q x (BitVec.ofNat 64 n)) =
      (Write.mk x.toNat 8 n).apply (bytes m) := by
  rw [← lowWrite x.toNat 8 n (by decide)]
  funext j
  have raw := write8_bytes m x.toNat (BitVec.ofNat 64 n) j fit
  rw [show BitVec.ofNat 64 x.toNat = x by simp] at raw
  rw [raw,Write.apply]
  split
  · exact (toLE_shift 8 (BitVec.ofNat 64 n) (j - x.toNat) (by omega)).symm
  · rfl

theorem writeFour (m : Mem) (x : Val) (n : Nat) (fit : x.toNat+4 ≤ 2^64) :
    bytes (m.writeSize .d x (BitVec.ofNat 64 n)) =
      (Write.mk x.toNat 4 n).apply (bytes m) := by
  have same : EthLib.Base.ByteOrder.toLE 4 (n % 2^64) = EthLib.Base.ByteOrder.toLE 4 n := by
    rw [← lowBytes (n % 2^64) 4 (by decide),Nat.mod_mod_of_dvd _ (by decide : 2^(8*4) ∣ 2^64),
      lowBytes n 4 (by decide)]
  funext j
  have raw := write4_bytes m x.toNat (BitVec.ofNat 64 n) j fit
  rw [show BitVec.ofNat 64 x.toNat = x by simp] at raw
  rw [raw,Write.apply]
  split
  · rw [← same]
    exact (toLE_shift 4 (BitVec.ofNat 64 n) (j - x.toNat) (by omega)).symm
  · rfl

theorem Good.keep (g : Good p a s m) (live : t.ms = s.ms) (state : t.regs.rdi = s.regs.rdi)
    (payload : t.regs.rdx = s.regs.rdx) (sp : t.regs.rsp = s.regs.rsp)
    (saved : ∀ r, preserved r → t.regs.get r = s.regs.get r) (mem : t.mem = s.mem) :
    Good p a t m := by
  refine ⟨by rw [mem]; exact g.text,live.trans g.live,state.trans g.state,payload.trans g.payload,
    sp.trans g.sp,by rw [mem]; exact g.ret,fun r h => (saved r h).trans (g.saved r h),?_⟩
  rw [mem,g.mem]

theorem Good.tick (g : Good p a s m) (c : Context p) (site : off ∈ body) (pc : s.rip = addr p.entry off) :
    Steps p.entry [observe p.entry off s] s (retire p.entry s off) :=
  X86_64.tick site g.text g.live pc c.canon

theorem Good.next (g : Good p a s m) (site : off ∈ body)
    (same : (retire p.entry s off).mem = s.mem) : Good p a (retire p.entry s off) m := by
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine g.keep rfl rfl rfl rfl ?_ same
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Good.write (g : Good p a s m) (c : Context p) (sz : Size)
    (which : sz = .q ∨ sz = .d) (d n : Nat) (fit : d+sz.bytes ≤ p.extent)
    (store : t = atPC p.entry off (X86_64.store s sz (p.state + BitVec.ofNat 64 d) (BitVec.ofNat 64 n))) :
    Good p a t ((relocate p ⟨d,sz.bytes,n⟩).apply m) := by
  subst t
  have pos : 0 < sz.bytes := by rcases which with rfl | rfl <;> decide
  have region := stateFits c.leases fit pos
  have valid := fits_top c.leases (Or.inl region)
  have nat : (p.state + BitVec.ofNat 64 d).toNat = p.state.toNat + d :=
    offset_nat (c.leases.valid p.stateRegion (by simp)) fit pos
  refine ⟨image_write _ _ _ _ _ g.text (leases_no_code c.leases (Or.inl region)),
    g.live,g.state,g.payload,g.sp,(write_lease c.leases _ _ sz _ (Or.inl region) rfl).trans g.ret,g.saved,?_⟩
  dsimp only [atPC,X86_64.store,relocate]
  rcases which with rfl | rfl
  · rw [writeWord _ _ _ valid,nat,g.mem]; rfl
  · rw [writeFour _ _ _ valid,nat,g.mem]; rfl

theorem checkZF (s : Cpu) (x y : Val) :
    (cmp s .q x y).flags.zf = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [cmp,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,Size.mask,mask]
  change (((x - y) &&& 18446744073709551615#64) &&& 18446744073709551615#64 == 0) = _
  rw [mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

end Quic.HeapAlloc.X86_64
