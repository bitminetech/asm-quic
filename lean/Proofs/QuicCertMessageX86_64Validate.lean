import Proofs.QuicCertMessageX86_64Walk

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

private theorem testZero (x : Val) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q x u f) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.uval, Value.trunc, Size.mask, qMask,
    ← BitVec.toNat_inj]

private theorem compareBelow (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask,
    BitVec.ult]

private theorem compareAbove (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Flags.subResult, Value.isZero,
    Value.uval, Value.trunc, Size.mask, qMask, BitVec.ult, ← BitVec.toNat_inj]
  bv_omega

def validation (k : Public) : List Row :=
  let bare := bare k.entry
  let read := fun i n => reading k.entry i (atOffset k.args n) 8
  [read 0 0, bare 1, bare 2] ++
    if k.count = 0 then [] else
    [bare 3, bare 4] ++
    if maxCertificate < k.count then [] else
    [read 5 8, bare 6] ++
    if k.sourceExtent < k.count then [] else
    [read 7 16, read 8 24, bare 9, bare 10] ++
    if k.destinationExtent < k.destinationOffset then [] else
    [bare 11, bare 12, bare 13, bare 14]

def validatedSite (k : Public) : Nat :=
  if expectedStatus k = 2 then 47 else if expectedStatus k = 1 then 45 else 15

structure ValidationResult (k : Public) (s t : Cpu) : Prop where
  worked : plan k.entry (validation k) s t
  pc : t.rip = site k.entry (validatedSite k)
  memory : t.mem = s.mem
  source : t.regs.rdi = k.src
  destination : t.regs.rdx = k.dst
  result : t.regs.rcx = k.written
  stack : t.regs.rsp = k.sp
  count : t.regs.rax.toNat = k.count
  offset : successful k → t.regs.r8.toNat = k.destinationOffset
  total : successful k → t.regs.r10 = BitVec.ofNat 64 (size k)

theorem validate (entry : Loaded os l s) :
    ValidationResult (key l s) s.cpu (along l.actualEntry s.cpu (validation (key l s))) := by
  let n := s.cpu.mem.readSize .q s.cpu.regs.rsi
  let cap := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi 8)
  let off := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi 16)
  let ext := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi 24)
  have source : (key l s).sourceExtent = cap.toNat := by
    change s.sourceExtent = cap.toNat
    unfold cap
    rw [entry.sourceExtentEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show s.sourceExtent < 2^64 from entry.geometry.sourceExtentWord)]
  have dest : (key l s).destinationExtent = ext.toNat := by
    change s.destinationExtent = ext.toNat
    unfold ext
    rw [entry.destinationExtentEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show s.destinationExtent < 2^64 from entry.geometry.destinationExtentWord)]
  have pc := entry.pc
  have readsN : s.cpu.mem.readSize .q s.cpu.regs.rsi = n := rfl
  have readsCap : s.cpu.mem.readSize .q (s.cpu.regs.rsi + BitVec.ofNat 64 8) = cap := rfl
  have readsOff : s.cpu.mem.readSize .q (s.cpu.regs.rsi + BitVec.ofNat 64 16) = off := rfl
  have readsExt : s.cpu.mem.readSize .q (s.cpu.regs.rsi + BitVec.ofNat 64 24) = ext := rfl
  have adjust (h : n.toNat ≤ 512) : (n + 13#64).toNat = n.toNat + 13 := by
    rw [BitVec.toNat_add, show (13#64).toNat = 13 by decide, Nat.mod_eq_of_lt (by omega)]
  have available (h : off.toNat ≤ ext.toNat) : (ext - off).toNat = ext.toNat - off.toNat :=
    BitVec.toNat_sub_of_le h
  have resultWord : n + 13#64 = BitVec.ofNat 64 (13 + n.toNat) := by
    rw [BitVec.ofNat_add]
    change n + 13#64 = 13#64 + BitVec.ofNat 64 n.toNat
    rw [show BitVec.ofNat 64 n.toNat = n from BitVec.ofNat_toNat 64 n]
    ac_rfl
  have kn : (key l s).count = n.toNat := rfl
  have ko : (key l s).destinationOffset = off.toNat := rfl
  have ka : (key l s).args = s.cpu.regs.rsi := rfl
  have ke : (key l s).entry = l.actualEntry := rfl
  have kr : (key l s).src = s.cpu.regs.rdi := rfl
  have kd : (key l s).dst = s.cpu.regs.rdx := rfl
  have kw : (key l s).written = s.cpu.regs.rcx := rfl
  have ks : (key l s).sp = s.cpu.regs.rsp := rfl
  by_cases empty : n.toNat = 0
  all_goals try (have _ : n.toNat ≠ 0 := empty; by_cases big : 512 < n.toNat)
  all_goals try (have _ : ¬ 512 < n.toNat := big; by_cases short : cap.toNat < n.toNat)
  all_goals try (have _ : ¬ cap.toNat < n.toNat := short; by_cases skipped : ext.toNat < off.toNat)
  all_goals try (have _ : ¬ ext.toNat < off.toNat := skipped
                 by_cases room : ext.toNat - off.toNat < 13 + n.toNat)
  all_goals try
    have adj : (n + 13#64).toNat = n.toNat + 13 := adjust (by omega)
  all_goals try
    have bounded : (13 + n.toNat) % (2^64) = 13 + n.toNat := Nat.mod_eq_of_lt (by omega)
  all_goals try
    have fits : (ext - off).toNat = ext.toNat - off.toNat := available (by omega)
  all_goals constructor
  all_goals
    try simp only [validation, kn, ko, source, dest, maxCertificate, *, if_pos, if_neg,
      List.cons_append, List.nil_append]
  all_goals
    try simp only [validatedSite, kn, ko, source, dest, size, messageSize, maxCertificate,
      expectedStatus, successful, status, *]
  all_goals
    simp only [along, List.foldl_cons, List.foldl_nil, plan, Prod.fst, Prod.snd,
      bare, reading, site, scalar, ReturnCanonical, logic, Cpu.undefBit, Oracle.draw,
      Regs.set, Regs.get, pc, ke, ka, readsN, readsCap, readsOff, readsExt, compareBelow, compareAbove,
      testZero, offsets, List.getElem!_cons_zero, List.getElem!_cons_succ, List.getElem!_nil,
      atOffset, BitVec.add_zero, Bool.decide_coe, decide_true, decide_false, if_true, if_false,
      Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceLT, false_or, or_false, true_implies,
      false_implies, true_and, and_true, *]
  all_goals
    try simp only [observe, selected, encodings, List.getElem!_cons_zero, List.getElem!_cons_succ,
      Ea.addr, Ea.offset, Regs.get, plain, readAt, BitVec.add_zero, and_true, true_and]
  all_goals
    try simp only [pc, atOffset, if_true, if_false, BitVec.add_zero, Bool.false_eq_true,
      Bool.decide_coe, Nat.reduceLT, Nat.reduceAdd, Nat.reduceEqDiff, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, true_or, false_or, or_true, or_false, true_implies,
      false_implies, and_true, true_and, eq_self, readsCap, readsOff, readsExt, *]
  all_goals
    try simp only [show (512 : Val).toNat = 512 by rfl, show (0 : Val) = 0#64 by rfl,
      show (8 : Val) = 8#64 by rfl, show (16 : Val) = 16#64 by rfl,
      show (24 : Val) = 24#64 by rfl, BitVec.add_zero, Bool.decide_coe, if_true, if_false,
      eq_self, true_and, and_true, decide_false, decide_true, Bool.false_eq_true, *]
  all_goals try rfl
  all_goals try omega

end Quic.CertMessage.X86_64
