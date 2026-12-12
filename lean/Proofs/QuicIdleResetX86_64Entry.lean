import Proofs.QuicIdleResetX86_64Steps

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

private theorem savedApart (s : Cpu) {p : Word} {n : Nat} (h : apart p n (frameBase s) 72) :
    ∀ item ∈ savedWords s, apart p n item.1 8 := by
  have one (off : Nat) (lt : off+8 ≤ 72) :
      apart p n (frameBase s+BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := off) (m := n) (n := 8) (by omega) lt
  intro w hw
  simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact one 8 (by decide)
  · exact one 16 (by decide)
  · exact one 24 (by decide)

private theorem imageStable (base : Word) (m : Mem) (stores : List (Word × Word))
    (h : memoryImage base m = byteImage) (sep : ∀ w ∈ stores, apart base byteImage.length w.1 8) :
    memoryImage base (stores.foldl (fun m (a,v) => m.writeSize .q a v) m) = byteImage := by
  rw [← h]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (foldRead stores base _ m sep i (List.mem_range.mp hi))

theorem save_equal : SaveExpected := by
  intro base s r w x e
  let f := frameBase s
  let m1 := s.mem.writeSize .q (f+8) s.regs.rdi
  let m2 := m1.writeSize .q (f+16) s.regs.rsi
  let m3 := m2.writeSize .q (f+24) s.regs.rdx
  let q4 := {s with regs := s.regs.set .rsp (f+8), flags := Flags.sub .q s.regs.rsp 56 s.flags, rip := address base 4}
  let q8 := {q4 with mem := m1, rip := address base 8}
  let q13 := {q8 with mem := m2, rip := address base 13}
  let q18 := {q13 with mem := m3, rip := address base 18}
  let q25 := move q18 .rcx (inputs s).localUs (address base 25)
  let q32 := move q25 .rax (inputs s).peerMs (address base 32)
  have code (n : Nat) :
      memoryImage base (((savedWords s).take n).foldl (fun m (a,v) => m.writeSize .q a v) s.mem) = byteImage :=
    imageStable base s.mem _ e.image
      (fun a ha => savedApart s e.codeStack a (List.mem_of_mem_take ha))
  have ip : s.rip = address base 0 := by simpa [address] using e.ip
  have step0 : Fetched base s [(address base 0, none, none)] q4 := by
    refine fetched base 0 s q4 ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ _
      e.image e.live ip rfl (by decide) ?_ ?_
    · change (s.rip, none, none) = _
      rw [ip]
    · rw [immediate_sub s .rsp 56 4 e.live]
      have sp : s.regs.rsp-56 = f+8 := by unfold f frameBase; bv_omega
      have pc : s.rip + BitVec.ofNat 64 4 = address base 4 := by rw [ip, sumAddr]
      change (s.setFlags (Flags.sub .q s.regs.rsp 56 s.flags) |>.setReg .q .rsp (s.regs.rsp-56) |>.setRip
        (s.rip + BitVec.ofNat 64 4)) = _
      rw [sp, pc]
      rfl
  have s4 : q4.regs.rsp = f+8 := rfl
  have s8 : q8.regs.rsp+8 = f+16 := by change f+8+8 = _; bv_omega
  have s13 : q13.regs.rsp+16 = f+24 := by change f+8+16 = _; bv_omega
  have step4 : Fetched base q4 [(address base 4, none, some (f+8,8))] q8 := by
    refine fetched base 4 q4 q8 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ _
      e.image e.live rfl rfl (by decide) ?_ ?_
    · change (q4.rip, none, some (q4.regs.rsp + 0#64 + BitVec.ofNat 64 0,8)) = _
      rw [BitVec.add_zero, show BitVec.ofNat 64 0 = (0#64) from rfl, BitVec.add_zero, s4]
    · refine (storeStep q4 (.reg .rdi) s.regs.rdi .rsp 0 4 e.live (Or.inr ⟨.rdi,rfl,rfl⟩)).trans ?_
      change { q4 with mem := q4.mem.writeSize .q (q4.regs.rsp + 0#64) s.regs.rdi, rip := address base 4 + BitVec.ofNat 64 4 } = _
      rw [BitVec.add_zero, s4, sumAddr]
  have step8 : Fetched base q8 [(address base 8, none, some (f+16,8))] q13 := by
    refine fetched base 8 q8 q13 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ _
      (code 1) e.live rfl rfl (by decide) ?_ ?_
    · change (q8.rip, none, some (q8.regs.rsp + 0#64 + BitVec.ofNat 64 8,8)) = _
      rw [BitVec.add_zero, show BitVec.ofNat 64 8 = (8 : Word) from rfl, s8]
    · refine (storeStep q8 (.reg .rsi) s.regs.rsi .rsp 8 5 e.live (Or.inr ⟨.rsi,rfl,rfl⟩)).trans ?_
      change { q8 with mem := q8.mem.writeSize .q (q8.regs.rsp+8) s.regs.rsi, rip := address base 8 + BitVec.ofNat 64 5 } = _
      rw [s8, sumAddr]
  have step13 : Fetched base q13 [(address base 13, none, some (f+24,8))] q18 := by
    refine fetched base 13 q13 q18 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ _
      (code 2) e.live rfl rfl (by decide) ?_ ?_
    · change (q13.rip, none, some (q13.regs.rsp + 0#64 + BitVec.ofNat 64 16,8)) = _
      rw [BitVec.add_zero, show BitVec.ofNat 64 16 = (16 : Word) from rfl, s13]
    · refine (storeStep q13 (.reg .rdx) s.regs.rdx .rsp 16 5 e.live (Or.inr ⟨.rdx,rfl,rfl⟩)).trans ?_
      change { q13 with mem := q13.mem.writeSize .q (q13.regs.rsp+16) s.regs.rdx, rip := address base 13 + BitVec.ofNat 64 5 } = _
      rw [s13, sumAddr]
  have data (off : Nat) (bound : off+8 ≤ connectionSize) :
      m3.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
    apply read_word_unchanged
    intro j hj
    exact foldRead (savedWords s) (s.regs.rdi + BitVec.ofNat 64 off) 8 s.mem
      (savedApart s (by simpa only [BitVec.add_zero] using
        (subApart e.connStack (i := off) (j := 0) (m := 8) (n := 72) bound (by decide)))) j hj
  have step18 : Fetched base q18 [(address base 18, some (s.regs.rdi+localOffset,8), none)] q25 := by
    refine fetched base 18 q18 q25 ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 2320}), 7⟩ _
      (code 3) e.live rfl rfl (by decide) ?_ ?_
    · simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, q18, q13, q8, q4, localOffset]
      rfl
    · refine (loadWord q18 .rcx .rdi 2320 7 e.live).trans ?_
      change move q18 .rcx (m3.readSize .q (s.regs.rdi + BitVec.ofNat 64 2320))
        (address base 18 + BitVec.ofNat 64 7) = _
      rw [data 2320 (by decide), sumAddr]
      rfl
  have step25 : Fetched base q25 [(address base 25, some (s.regs.rdi+peerOffset,8), none)] q32 := by
    refine fetched base 25 q25 q32 ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2040}), 7⟩ _
      (code 3) e.live rfl rfl (by decide) ?_ ?_
    · simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, q25, move, q18, q13, q8, q4, peerOffset]
      rfl
    · refine (loadWord q25 .rax .rdi 2040 7 e.live).trans ?_
      change move q25 .rax (m3.readSize .q (s.regs.rdi + BitVec.ofNat 64 2040))
        (address base 25 + BitVec.ofNat 64 7) = _
      rw [data 2040 (by decide), sumAddr]
      rfl
  exact ⟨q32, append step0 (append step4 (append step8 (append step13 (append step18 step25)))),
    rfl, e.live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Quic.IdleReset.X86_64
