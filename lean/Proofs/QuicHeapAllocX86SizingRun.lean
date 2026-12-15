import Proofs.QuicHeapAllocX86Invariant

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

def Goes (p : Buffers) (a : Invocation) (s : Cpu) (z : Segment) (phase : Phase) (m : Bytes) :=
  ∃ t, Steps p.entry (xTrace p z) s t ∧ Hold p a phase m t

theorem start (e : LoadedEntry l a) (h : Heap (stateBytes (bytes a.initial.mem)
    (buffers l.actualEntry a)) a.extent) :
    let p := buffers l.actualEntry a
    let n := requestWord (bytes a.initial.mem) p
    if blockBytes h.top < n + 16 then Goes p a a.initial .guard .empty (bytes a.initial.mem)
    else Goes p a a.initial .initialize (.sizing n h.top 6) (bytes a.initial.mem) := by
  let p := buffers l.actualEntry a
  let n := requestWord (bytes a.initial.mem) p
  let s := entryPrefix l.actualEntry a.initial
  have words := input_values e h
  have minimum := block_min h.minimum
  have req : s.regs.rsi.toNat = n := words.2
  have left : s.regs.rax.toNat = blockBytes h.top - 16 := by
    change (a.initial.mem.readSize .q (p.state + 952) - 16).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, words.1]; change 16 ≤ _; omega), words.1]
    rfl
  have pre := entry_prefix e
  have cmp := check_large (s := s) e.image e.live rfl (e.canonicalCode 218 (by decide))
  have g := Good.initial e
  dsimp only
  split
  · rename_i bad
    change blockBytes h.top < n+16 at bad
    rw [decide_eq_true (by omega : s.regs.rax.toNat < s.regs.rsi.toNat)] at cmp
    refine ⟨guarded l.actualEntry s true,steps_append pre cmp,?_,rfl⟩
    exact g.keep rfl rfl rfl rfl (by intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl
  · rename_i fit
    change ¬ blockBytes h.top < n+16 at fit
    rw [decide_eq_false (by omega : ¬ s.regs.rax.toNat < s.regs.rsi.toNat)] at cmp
    let u := guarded l.actualEntry s false
    have tail := setup_steps (s := u) e.image e.live rfl
    refine ⟨sizingSetup l.actualEntry u,steps_append pre (steps_append cmp tail),?_,rfl,?_,?_,rfl,rfl⟩
    · exact g.keep rfl rfl rfl rfl (by intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl
    · change a.initial.mem.readSize .q (p.state+952) = _
      rw [← words.1]; simp [p]
    · change s.regs.rsi + 16 = BitVec.ofNat 64 (n+16)
      rw [← req,BitVec.ofNat_add]; simp

theorem grow (c : Context p) {n k top : Nat} (small : blockBytes k < n+16)
    (fit : n+16 ≤ blockBytes top) (bound : top < 64)
    (h : Hold p a (.sizing n top k) m s) :
    Goes p a s .grow (.sizing n top (k+1)) m := by
  obtain ⟨g,pc,sz,req,order,block⟩ := h
  have max := block_max bound
  have test : s.regs.r10.toNat < s.regs.rsi.toNat := by
    rw [req,block,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨_,repeat_steps g.text g.live pc (c.canon 38 (by decide)) test,?_,rfl,sz,req,?_,?_⟩
  · exact g.keep rfl rfl rfl rfl (by intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl
  · change s.regs.rcx + 1 = _
    rw [order,BitVec.ofNat_add]; rfl
  · change s.regs.r10 + s.regs.r10 = _
    rw [block,block_double,Nat.mul_two,BitVec.ofNat_add]

theorem seek (c : Context p) {n k top : Nat} (fits : n+16 ≤ blockBytes k) (bound : k < 64)
    (h : Hold p a (.sizing n top k) m s) :
    Goes p a s .seek (.scan top k k) m := by
  obtain ⟨g,pc,sz,req,order,block⟩ := h
  have max := block_max bound
  have test : s.regs.rsi.toNat ≤ s.regs.r10.toNat := by
    rw [req,block,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have pre := pass_steps g.text g.live pc (c.canon 51 (by decide)) test
  have tail := tick (s := sizingPass p.entry s) (off := 51) (by decide) g.text g.live rfl c.canon
  refine ⟨_,steps_append pre tail,?_,rfl,sz,order,order,block⟩
  exact g.keep rfl rfl rfl rfl (by intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl

theorem clear (h : Hold p a .empty m s) : Goes p a s .clear (.publish 0) m := by
  obtain ⟨g,pc⟩ := h
  refine ⟨_,emptyToStore g.text g.live pc,?_,rfl,rfl⟩
  exact g.keep rfl rfl rfl rfl (by intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl

theorem finish (c : Context p) (canon : canonical p.continuation = true) {v : Nat}
    (h : Hold p a (.publish v) m s) :
    Goes p a s .finish .returned ((Write.mk p.payload.toNat 8 v).apply m) := by
  obtain ⟨g,pc,value⟩ := h
  have scope : inside p.payloadRegion s.regs.rdx 8 := by
    rw [g.payload]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  have link : (s.mem.writeSize .q s.regs.rdx s.regs.rsi).readSize .q s.regs.rsp = p.continuation := by
    rw [g.sp,write_lease c.leases _ _ .q _ (Or.inr scope) rfl,g.ret]
  have code := storeToReturn g.text g.live pc (leases_no_code c.leases (Or.inr scope))
    (by rwa [link])
  dsimp only at code
  have trace := code
  rw [g.payload,g.sp] at trace
  refine ⟨_,trace,link,rfl,congrArg (· + 8) g.sp,g.live,?_,?_⟩
  · intro r hr
    refine Eq.trans ?_ (g.saved r hr)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change bytes (s.mem.writeSize .q s.regs.rdx s.regs.rsi) = _
    have fit := fits_top c.leases (Or.inr (Or.inr scope))
    rw [value,writeWord _ _ _ fit,g.payload,g.mem]

end Quic.HeapAlloc.X86_64
