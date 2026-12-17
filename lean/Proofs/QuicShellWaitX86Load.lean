import Proofs.QuicShellWaitX86Guard



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem scaledIndex (x : Val) : (Value.imulPair .q x 40).1 = x * 40 := by
  have low (v : Int) : BitVec.ofNat 64 ((v % 2^128).toNat % 2^64) = BitVec.ofInt 64 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_mod]
    change (v % 2^128).toNat % (2^64 : Int).toNat = (v % 2^64).toNat
    rw [← Int.toNat_emod (Int.emod_nonneg _ (by decide)) (by decide),
      Int.emod_emod_of_dvd _ (show (2^64:Int) ∣ 2^128 from ⟨2^64,by decide⟩)]
  have signed : Value.sval .q x = x.toInt := by
    rw [Value.sval,fullVal,BitVec.toInt_eq_toNat_cond]
    change (if x.msb then (x.toNat:Int) - 18446744073709551616 else x.toNat) = _
    simp only [BitVec.msb_eq_decide,decide_eq_true_eq];split <;> split <;> omega
  change BitVec.ofNat 64 (((Value.sval .q x * 40) % 2^128).toNat % 2^64) = _
  rw [low,signed,BitVec.ofInt_mul,BitVec.ofInt_toInt];rfl


theorem index (base : Word) (i : Nat) :
    base + BitVec.ofNat 64 i * 40 + 16 = plus base (16+40*i) := by
  simp only [plus,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.mul_comm]
  rw [BitVec.add_assoc,BitVec.add_comm _ 16];rfl

theorem load_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 136 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 136 4 .none,cpu .wait .linuxX86 p 140 5 (.buffer .read (16+40*i) 8)] t ∧
      Loop .linux p s w us i 145 t ∧ t.regs.rax = w.sockets[i] := by
  have len := input.permitted.1
  have same := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.readSize .q (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := op496bc528 u
  have pc0 : u.rip = plus p.entry 136 := h.loc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ = ⟨plus p.entry 136,4,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488b440310 t1
  have pc1 : t1.rip = plus p.entry 140 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have addr : t1.regs.rbx+t1.regs.rax+16 = plus p.arg (16+40*i) := by
    change u.regs.rbx+(Value.imulPair .q u.regs.r13 40).1+16 = _
    rw [scaledIndex,h.arg,h.idx,index]
  have ev1 : observe t1 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 140,5,Operand.data .wait .linuxX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] <;> exact addr
  have loc : t2.rip = plus p.entry 145 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 136 4 .none,cpu .wait .linuxX86 p 140 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 136 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc528_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 140 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b440310_eq t1 h.live]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.readSize .q (t1.regs.rbx+t1.regs.rax+16) = _
  rw [addr];exact value

theorem load_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 101 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 101 4 .none,cpu .wait .macosX86 p 105 5 (.buffer .read (16+40*i) 8)] t ∧
      Loop .macos p s w us i 110 t ∧ t.regs.rax = w.sockets[i] := by
  have len := input.permitted.1
  have same := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.readSize .q (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := op496bc528 u
  have pc0 : u.rip = plus p.entry 101 := h.loc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ = ⟨plus p.entry 101,4,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488b440310 t1
  have pc1 : t1.rip = plus p.entry 105 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have addr : t1.regs.rbx+t1.regs.rax+16 = plus p.arg (16+40*i) := by
    change u.regs.rbx+(Value.imulPair .q u.regs.r13 40).1+16 = _
    rw [scaledIndex,h.arg,h.idx,index]
  have ev1 : observe t1 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 105,5,Operand.data .wait .macosX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] <;> exact addr
  have loc : t2.rip = plus p.entry 110 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 101 4 .none,cpu .wait .macosX86 p 105 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 101 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc528_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 105 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b440310_eq t1 h.live]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.readSize .q (t1.regs.rbx+t1.regs.rax+16) = _
  rw [addr];exact value

theorem load_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 88 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 88 4 .none,cpu .wait .windowsX86 p 92 5 (.buffer .read (16+40*i) 8)] t ∧
      Loop .windows p s w us i 97 t ∧ t.regs.rax = w.sockets[i] := by
  have len := input.permitted.1
  have same := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.readSize .q (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := op496bc528 u
  have pc0 : u.rip = plus p.entry 88 := h.loc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ = ⟨plus p.entry 88,4,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488b440310 t1
  have pc1 : t1.rip = plus p.entry 92 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have addr : t1.regs.rbx+t1.regs.rax+16 = plus p.arg (16+40*i) := by
    change u.regs.rbx+(Value.imulPair .q u.regs.r13 40).1+16 = _
    rw [scaledIndex,h.arg,h.idx,index]
  have ev1 : observe t1 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 92,5,Operand.data .wait .windowsX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] <;> exact addr
  have loc : t2.rip = plus p.entry 97 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 88 4 .none,cpu .wait .windowsX86 p 92 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 88 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc528_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 92 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b440310_eq t1 h.live]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.readSize .q (t1.regs.rbx+t1.regs.rax+16) = _
  rw [addr];exact value

end Quic.ShellTime.X86_64.WaitProof
