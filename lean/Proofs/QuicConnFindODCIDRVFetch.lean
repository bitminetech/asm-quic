import Proofs.QuicConnFindODCIDRVDecode
import Proofs.QuicConnFindODCIDWords
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}

abbrev r : BitVec 5 → regidx := .Regidx

def site (l : Load .linuxRV) (off : Nat) := l.actualEntry + BitVec.ofNat 64 off

structure Ready {l : Load .linuxRV} {x : Invocation} (e : Entry l x) (off : Nat) (s : RAMMachine) : Prop where
  frame : ProtectedFrame e.footprint x.cpu s
  pc : s.regs.get? .PC = some (site l off)

def half (off : Nat) : BitVec 16 :=
  (image .linuxRV)[off+1]!.toBitVec ++ (image .linuxRV)[off]!.toBitVec

theorem aligned (e : Entry l x) (off : Nat) (multiple : off % 4 = 0) :
    (site l off).toNat % 4 = 0 := by
  unfold site
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
  simp [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), e.pcAligned, multiple]

private theorem group (a b c d : BitVec 8) :
    a ++ b ++ c ++ d = (a ++ b) ++ (c ++ d) := by
  rw [BitVec.append_assoc]; rfl

theorem codeAt (e : Entry l x) (bound : off+4 ≤ (image .linuxRV).length) :
    mappedBytes x.mapping (site l off) 4 = half (off+2) ++ half off := by
  have octet (j : Nat) (lt : j < (image .linuxRV).length) :
      x.mapping.byteAt (site l j) = (image .linuxRV)[j]!.toBitVec := by
    rw [getElem!_pos (image .linuxRV) j lt]
    exact e.codeBytes ⟨j,lt⟩
  have step (j : Nat) : site l j + 1#64 = site l (j+1) := by
    rw [site,site,BitVec.ofNat_add,BitVec.add_assoc]
  simp only [mappedBytes,step]
  rw [octet _ (by omega),octet _ (by omega),octet _ (by omega),octet _ (by omega),group]
  rfl

theorem opcode (h : Ready e off s) (op : instruction) (member : off ∈ offsets .linuxRV)
    (multiple : off % 4 = 0) (bound : off + 4 ≤ (image .linuxRV).length)
    (full : isRVC (half off) = false)
    (decode : (encdec_backwards (half (off+2) ++ half off)).run s = .ok op s) :
    fetchOpcode.run s = .ok (some op) s := by
  have al := aligned e off multiple
  have word : is_aligned_vaddr (.Virtaddr (site l off)) 4 = true := by
    rw [word_aligned_of_toNat, decide_eq_true al]
  obtain ⟨scope,_,grant⟩ := e.code off member
  have ram := e.platform.transport _ _ _ _ _ h.frame.1 h.frame.2 scope grant
  have data := fetch_bytes_from_RAM (site l off) ram
  change (fetch_bytes (site l off) (site l off) 4).run s =
    .ok (.FetchBytes_Success (mappedBytes x.mapping (site l off) 4)) s at data
  rw [codeAt e bound] at data
  have fetched := fetch_from_granules s _ _ _ h.pc (halfword_aligned_of_toNat _ (by omega))
    (zca_of_frame h.frame e.misa) (fun _ => data) (by simp [word]) (by simp [word])
  simp only [full,Bool.false_eq_true,if_false] at fetched
  simp only [fetchOpcode,run_bind,run_map,fetched,decode,run_pure]

def Prefix (target : Word) (a : RAMMachine) (tr : Trace) (b : RAMMachine) : Prop :=
  ∀ {tail u}, Fetched target b tail u → Fetched target a (join tr tail) u

theorem Prefix.append {target : Word} {a b c : RAMMachine} {u v : Trace}
    (left : Prefix target a u b) (right : Prefix target b v c) :
    Prefix target a (join u v) c := by
  intro tail d h
  simpa only [join,List.append_assoc] using left (right h)

def stage (l : Load .linuxRV) (s : RAMMachine) (off : Nat) :=
  put s .nextPC (site l (off+4))

theorem one {op : instruction} {next : Word} {data : List Event}
    (h : Ready e off s) (bound : off < (image .linuxRV).length)
    (decode : fetchOpcode.run s = .ok (some op) s)
    (events : observe s op = data)
    (effect : (executeSite op).run (stage l s off) = .ok (.Retire_Success ()) t)
    (pc : t.regs.get? .nextPC = some next) :
    Prefix (l.actualCall+4) s (emit l.actualEntry [(off,4)] data) (put t .PC next) := by
  intro tail u rest
  have retired := retire_decoded executeSite 4 op _ _ h.pc (after := t)
    (by simpa only [stage,site,BitVec.ofNat_add,BitVec.add_assoc] using effect) pc
  rw [← events]
  exact Fetched.next h.pc (Ne.symm (e.returnSeparate off bound)) decode retired rest

theorem ins0 (h : Ready e 0 s) :
    fetchOpcode.run s = .ok (some (.LOAD (0, r 14, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode0 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins4 (h : Ready e 4 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (32, r 0, r 6, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode4 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins8 (h : Ready e 8 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (192, r 6, r 5, .BLTU))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode8 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins12 (h : Ready e 12 s) :
    fetchOpcode.run s = .ok (some (.LOAD (0, r 10, r 14, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode12 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins16 (h : Ready e 16 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (20, r 0, r 6, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode16 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins20 (h : Ready e 20 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (188, r 14, r 6, .BLTU))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode20 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins24 (h : Ready e 24 s) :
    fetchOpcode.run s = .ok (some (.LOAD (920, r 13, r 16, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode24 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins28 (h : Ready e 28 s) :
    fetchOpcode.run s = .ok (some (.LOAD (912, r 13, r 17, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode28 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins32 (h : Ready e 32 s) :
    fetchOpcode.run s = .ok (some (.RTYPE (r 17, r 13, r 17, .ADD))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode32 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins36 (h : Ready e 36 s) :
    fetchOpcode.run s = .ok (some (.LOAD (0, r 11, r 11, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode36 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins40 (h : Ready e 40 s) :
    fetchOpcode.run s = .ok (some (.UTYPE (1, r 7, .LUI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode40 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins44 (h : Ready e 44 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (2520, r 7, r 7, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode44 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins48 (h : Ready e 48 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (160, r 0, r 16, .BEQ))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode48 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins52 (h : Ready e 52 s) :
    fetchOpcode.run s = .ok (some (.LOAD (4, r 17, r 5, true, 4))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode52 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins56 (h : Ready e 56 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (132, r 0, r 5, .BEQ))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode56 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins60 (h : Ready e 60 s) :
    fetchOpcode.run s = .ok (some (.LOAD (16, r 17, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode60 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins64 (h : Ready e 64 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (124, r 0, r 5, .BEQ))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode64 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins68 (h : Ready e 68 s) :
    fetchOpcode.run s = .ok (some (.LOAD (8, r 17, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode68 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins72 (h : Ready e 72 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (1, r 0, r 6, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode72 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins76 (h : Ready e 76 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (112, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode76 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins80 (h : Ready e 80 s) :
    fetchOpcode.run s = .ok (some (.LOAD (32, r 17, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode80 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins84 (h : Ready e 84 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (104, r 11, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode84 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins88 (h : Ready e 88 s) :
    fetchOpcode.run s = .ok (some (.LOAD (232, r 17, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode88 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins92 (h : Ready e 92 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (96, r 14, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode92 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins96 (h : Ready e 96 s) :
    fetchOpcode.run s = .ok (some (.LOAD (8, r 10, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode96 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins100 (h : Ready e 100 s) :
    fetchOpcode.run s = .ok (some (.LOAD (240, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode100 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins104 (h : Ready e 104 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (84, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode104 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins108 (h : Ready e 108 s) :
    fetchOpcode.run s = .ok (some (.LOAD (16, r 10, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode108 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins112 (h : Ready e 112 s) :
    fetchOpcode.run s = .ok (some (.LOAD (248, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode112 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins116 (h : Ready e 116 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (72, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode116 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins120 (h : Ready e 120 s) :
    fetchOpcode.run s = .ok (some (.LOAD (24, r 10, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode120 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins124 (h : Ready e 124 s) :
    fetchOpcode.run s = .ok (some (.LOAD (256, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode124 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins128 (h : Ready e 128 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (60, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode128 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins132 (h : Ready e 132 s) :
    fetchOpcode.run s = .ok (some (.LOAD (0, r 12, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode132 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins136 (h : Ready e 136 s) :
    fetchOpcode.run s = .ok (some (.LOAD (40, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode136 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins140 (h : Ready e 140 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (48, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode140 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins144 (h : Ready e 144 s) :
    fetchOpcode.run s = .ok (some (.LOAD (8, r 12, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode144 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins148 (h : Ready e 148 s) :
    fetchOpcode.run s = .ok (some (.LOAD (48, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode148 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins152 (h : Ready e 152 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (36, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode152 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins156 (h : Ready e 156 s) :
    fetchOpcode.run s = .ok (some (.LOAD (16, r 12, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode156 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins160 (h : Ready e 160 s) :
    fetchOpcode.run s = .ok (some (.LOAD (56, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode160 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins164 (h : Ready e 164 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (24, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode164 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins168 (h : Ready e 168 s) :
    fetchOpcode.run s = .ok (some (.LOAD (24, r 12, r 5, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode168 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins172 (h : Ready e 172 s) :
    fetchOpcode.run s = .ok (some (.LOAD (64, r 17, r 6, false, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode172 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins176 (h : Ready e 176 s) :
    fetchOpcode.run s = .ok (some (.BTYPE (12, r 6, r 5, .BNE))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode176 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins180 (h : Ready e 180 s) :
    fetchOpcode.run s = .ok (some (.RTYPE (r 13, r 17, r 17, .SUB))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode180 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins184 (h : Ready e 184 s) :
    fetchOpcode.run s = .ok (some (.JAL (28, r 0))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode184 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins188 (h : Ready e 188 s) :
    fetchOpcode.run s = .ok (some (.RTYPE (r 7, r 17, r 17, .ADD))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode188 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins192 (h : Ready e 192 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (4095, r 16, r 16, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode192 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins196 (h : Ready e 196 s) :
    fetchOpcode.run s = .ok (some (.JAL (2097004, r 0))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode196 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins200 (h : Ready e 200 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (1, r 0, r 10, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode200 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins204 (h : Ready e 204 s) :
    fetchOpcode.run s = .ok (some (.JALR (0, r 1, r 0))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode204 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins208 (h : Ready e 208 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (0, r 0, r 17, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode208 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins212 (h : Ready e 212 s) :
    fetchOpcode.run s = .ok (some (.STORE (0, r 17, r 15, 8))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode212 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins216 (h : Ready e 216 s) :
    fetchOpcode.run s = .ok (some (.ITYPE (0, r 0, r 10, .ADDI))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode216 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))

theorem ins220 (h : Ready e 220 s) :
    fetchOpcode.run s = .ok (some (.JALR (0, r 1, r 0))) s :=
  opcode h _ (by decide) (by decide) (by decide) (by decide)
    (decode220 s (landing_disabled_of_frame h.frame e.misa e.supervisor e.machine e.privilege))


end Quic.ConnFindODCID.RISCV64
