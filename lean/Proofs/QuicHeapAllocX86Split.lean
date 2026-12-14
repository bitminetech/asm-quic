import Proofs.QuicHeapAllocX86Unlink

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

theorem truncOrder {k : Nat} (bound : k < 64) :
    Value.trunc .d (BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  change (k % 2^64) &&& (2^32-1) = k % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : k < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem divide (c : Context p) {start offset want k : Nat}
    (bound : k+1 < 64) (lower : want ≤ k)
    (fits : start+offset+blockBytes k+24 ≤ p.extent) (header : fixedBytes ≤ p.extent)
    (h : Hold p a (.splitting start offset want (k+1)) m s) :
    Goes p a s (.divide start offset k) (.splitting start offset want k)
      (commit p m (splitWrites start offset k)) := by
  obtain ⟨g,pc,base,idx,ptr,req,order,power⟩ := h
  let s126 := retire p.entry s 126
  have t126 := g.tick c (off := 126) (by decide) pc
  have g126 : Good p a s126 m := g.next (off := 126) (by decide) rfl
  let s129 := retire p.entry s126 129
  have t129 := g126.tick c (off := 129) (by decide) rfl
  have g129 : Good p a s129 m := g126.next (off := 129) (by decide) rfl

  have cont : s129.rip = addr p.entry 131 := by
    change addr p.entry (if (cmp s .q s.regs.rcx s.regs.r9).flags.zf then 182 else 131) = _
    have ne : BitVec.ofNat 64 (k+1) ≠ BitVec.ofNat 64 want := by
      intro h
      have z := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
      omega
    rw [checkZF,order,req,if_neg (by simpa using ne)]
  let s131 := retire p.entry s129 131
  have t131 := g129.tick c (off := 131) (by decide) cont
  have g131 : Good p a s131 m := g129.next (off := 131) (by decide) rfl
  let s134 := retire p.entry s131 134
  have t134 := g131.tick c (off := 134) (by decide) rfl
  have g134 : Good p a s134 m := g131.next (off := 134) (by decide) rfl
  let s137 := retire p.entry s134 137
  have t137 := g134.tick c (off := 137) (by decide) rfl
  have g137 : Good p a s137 m := g134.next (off := 137) (by decide) rfl

  have dec : s137.regs.rcx = BitVec.ofNat 64 k := by
    change s.regs.rcx - 1 = _
    rw [order,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have half : s137.regs.r10 = BitVec.ofNat 64 (blockBytes k) := by
    change s.regs.r10 >>> (1 : Nat) = _
    rw [power,shift_block (by omega) bound]; rfl
  have upper : s137.regs.rax = BitVec.ofNat 64 (offset+blockBytes k) := by
    change s.regs.r11+s137.regs.r10 = _
    rw [idx,half,BitVec.ofNat_add]
  have trunc : Value.trunc .d s137.regs.rcx = BitVec.ofNat 64 k := by
    rw [dec,truncOrder (by omega)]
  have addr0 : s137.regs.r8+s137.regs.rax = p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)) := by
    change s.regs.r8+s137.regs.rax = _
    rw [base,upper,stateAdd]
  let s141 := retire p.entry s137 141
  have t141 := g137.tick c (off := 141) (by decide) rfl
  have obs141 : observe p.entry 141 s137 = ⟨p.entry + 141,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4)⟩ := by
    rw [← addr0]; rfl
  rw [obs141] at t141
  have g141 := g137.write (t := s141) (off := 145) c .d (by decide)
    (start+(offset+blockBytes k)) (k) (show (start+(offset+blockBytes k))+4 ≤ p.extent from by omega)
    (by rw [← addr0]; rw [← trunc]; rfl)
  have addr4 : s137.regs.r8+s137.regs.rax+4 = p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4) := by
    rw [addr0]; exact stateAdd _ _ _
  let s145 := retire p.entry s141 145
  have t145 := g141.tick c (off := 145) (by decide) rfl
  have obs145 : observe p.entry 145 s141 = ⟨p.entry + 145,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4)⟩ := by
    rw [← addr4]; rfl
  rw [obs145] at t145
  have g145 := g141.write (t := s145) (off := 154) c .d (by decide)
    (start+(offset+blockBytes k)+4) (1) (show (start+(offset+blockBytes k)+4)+4 ≤ p.extent from by omega)
    (by rw [← addr4]; rfl)
  have addr8 : s137.regs.r8+s137.regs.rax+8 = p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8) := by
    rw [addr0]; exact stateAdd _ _ _
  let s154 := retire p.entry s145 154
  have t154 := g145.tick c (off := 154) (by decide) rfl
  have obs154 : observe p.entry 154 s145 = ⟨p.entry + 154,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8)⟩ := by
    rw [← addr8]; rfl
  rw [obs154] at t154
  have g154 := g145.write (t := s154) (off := 163) c .q (by decide)
    (start+(offset+blockBytes k)+8) (noBlock) (show (start+(offset+blockBytes k)+8)+8 ≤ p.extent from by omega)
    (by rw [← addr8]; rfl)
  have addr16 : s137.regs.r8+s137.regs.rax+16 = p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16) := by
    rw [addr0]; exact stateAdd _ _ _
  let s163 := retire p.entry s154 163
  have t163 := g154.tick c (off := 163) (by decide) rfl
  have obs163 : observe p.entry 163 s154 = ⟨p.entry + 163,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8)⟩ := by
    rw [← addr16]; rfl
  rw [obs163] at t163
  have g163 := g154.write (t := s163) (off := 172) c .q (by decide)
    (start+(offset+blockBytes k)+16) (noBlock) (show (start+(offset+blockBytes k)+16)+8 ≤ p.extent from by omega)
    (by rw [← addr16]; rfl)

  have slot : s137.regs.rdi + s137.regs.rcx*8 + 968 = p.state + BitVec.ofNat 64 (headField k) := by
    rw [g137.state,dec,head_address]
  let s172 := retire p.entry s163 172
  have t172 := g163.tick c (off := 172) (by decide) rfl
  have obs172 : observe p.entry 172 s163 = ⟨p.entry + 172,8,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
    rw [← slot]; rfl
  rw [obs172] at t172
  have g172 := g163.write (t := s172) (off := 180) c .q (by decide)
    (headField k) (offset+blockBytes k) (show (headField k)+8 ≤ p.extent from Nat.le_trans (head_fits (by omega)) header)
    (by rw [← slot]; rw [← upper]; rfl)

  have t180 := g172.tick c (off := 180) (by decide) rfl
  exact ⟨_, steps_append t126 (steps_append t129 (steps_append t131 (steps_append t134 (steps_append t137 (steps_append t141 (steps_append t145 (steps_append t154 (steps_append t163 (steps_append t172 (t180)))))))))),
    g172.next (off := 180) (by decide) rfl,rfl,base,idx,ptr,req,dec,half⟩

end Quic.HeapAlloc.X86_64
