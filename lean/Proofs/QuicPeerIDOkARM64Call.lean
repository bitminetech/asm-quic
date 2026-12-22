import Proofs.QuicPeerIDOkARM64Long
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

theorem Header.keep (h : Header s m q)
    (same : ∀ i, i < 24 ∨ (158 ≤ i ∧ i < 160) → l.cells (loc s i) = m.cells (loc s i)) :
    Header s l q := by
  have words (i : Nat) (fit : i+8 ≤ 24) :
      l.read64 (loc s i) = m.read64 (loc s i) := by
    apply read64_agrees
    intro j hj
    rw [locAdd];exact same _ (.inl (by omega))
  unfold Header at *
  split at h <;> rename_i mode
  · rw [if_pos mode]
    simpa only [Memory.read8,same 158 (.inr (by decide)),same 159 (.inr (by decide))] using h
  · rw [if_neg mode,words 0 (by decide),words 8 (by decide),words 16 (by decide)]
    exact h

theorem Header.write (h : Header s m q) (e : Entry base delta s)
    (hi : i+8 ≤ 352) (lo : 304 ≤ i) (x : Address) :
    Header s (m.write64 (loc s i) x) q := by
  apply h.keep
  intro k hk
  apply write64_outside
  intro j hj
  rw [locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem hostNat (e : Entry base delta s) : (host s).toNat = (tls s).toNat+320 :=
  offsetNat _ 320 (by have := e.tlsEnd;omega)

theorem destAlign (e : Entry base delta s) (q : Bool) : (dest s q).toNat % 8 = 0 := by
  have lo := e.room
  have al := spMod e
  unfold dest
  rw [locNat e (by cases q <;> decide)]
  cases q <;> simp [destIndex] <;> omega

theorem alignedPair (e : Entry base delta s) (q : Bool) : (dest s q ||| host s) &&& 7 = 0 := by
  have low (z : Address) (h : z.toNat%8 = 0) : z &&& 7 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod z.toNat 3).trans h
  have dis (x y : Address) : (x ||| y) &&& 7 = (x &&& 7) ||| (y &&& 7) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (7 : Address).getLsbD i <;> rfl
  rw [dis,low _ (destAlign e q),low _ (by rw [hostNat e];have := e.tlsAligned;omega)];rfl

def resume (q : Bool) : Nat := if q then 96 else 236

structure CopyStart (base : Address) (s t : State) (q : Bool) : Prop where
  pc : t.pc = copyPC base
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  count : reg t 21 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  src : reg t 1 = host s
  dst : reg t 0 = dest s q
  arg : reg t 2 = loc s 304
  amount : t.mem.read64 (loc s 304) = BitVec.ofNat 64 (size s)
  lr : t.readReg64 .lr = offset base (resume q)
  stable : Stable s t.mem
  header : Header s t.mem q

def logShort (base : Address) (s : State) : List Event :=
  [⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[(.write,loc s 304,8)]⟩,⟨base+68,4,[]⟩,⟨base+72,4,[(.write,loc s 312,8)]⟩,⟨base+76,4,[]⟩,⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩,⟨base+92,4,[]⟩]

theorem callShort (e : Entry base delta s) (h : Ready base s t true) :
    ∃ u, Path base delta t (logShort base s) u ∧ CopyStart base s u true := by
  have pc13 : t.pc = offset base (4*13) := h.pc
  have s13 := h.stable
  have p13 := one (s:=t) (k:=13) (s13.code e) (by decide) pc13 h.live (dec13 e)
    (op13_eq _ _)
  let z14 := op13 t
  have pc14 : z14.pc = offset base (4*14) := stepPC (v:=t) (i:=13) pc13 rfl
  have p14 := one (s:=z14) (k:=14) (s13.code e) (by decide) pc14 h.live (dec14 e)
    (op14_eq _ _)
  let z15 := op14 z14
  have pc15 : z15.pc = offset base (4*15) := stepPC (v:=z14) (i:=14) pc14 rfl
  have p15 := one (s:=z15) (k:=15) (s13.code e) (by decide) pc15 h.live (dec15 e)
    (op15_eq _ _)
  let z16 := op15 z15
  have pc16 : z16.pc = offset base (4*16) := stepPC (v:=z15) (i:=15) pc15 rfl
  have sp16 : z16.sp = buf s := h.sp
  have p16 := one (s:=z16) (k:=16) (s13.code e) (by decide) pc16 h.live (dec16 e)
    (op16_eq _ _ (bufAlign e sp16) (by rw [sp16];exact s13.grant e (i:=304) (by decide)))
  let z17 := op16 z16
  have pc17 : z17.pc = offset base (4*17) := stepPC (v:=z16) (i:=16) pc16 rfl
  have m17 : z17.mem = z16.mem.write64 (loc s 304) (reg z16 2) := by
    change z16.mem.write64 (z16.sp+304) _ = _
    rw [sp16];rfl
  have s17 : Stable s z17.mem := by
    rw [m17];exact s13.word e (by unfold Writable;decide) _
  have p17 := one (s:=z17) (k:=17) (s17.code e) (by decide) pc17 h.live (dec17 e)
    (op17_eq _ _)
  let z18 := op17 z17
  have pc18 : z18.pc = offset base (4*18) := stepPC (v:=z17) (i:=17) pc17 rfl
  have sp18 : z18.sp = buf s := h.sp
  have p18 := one (s:=z18) (k:=18) (s17.code e) (by decide) pc18 h.live (dec18 e)
    (op18_eq _ _ (bufAlign e sp18) (by rw [sp18];exact s17.grant e (i:=312) (by decide)))
  let z19 := op18 z18
  have pc19 : z19.pc = offset base (4*19) := stepPC (v:=z18) (i:=18) pc18 rfl
  have m19 : z19.mem = z18.mem.write64 (loc s 312) (reg z18 2) := by
    change z18.mem.write64 (z18.sp+312) _ = _
    rw [sp18];rfl
  have s19 : Stable s z19.mem := by
    rw [m19];exact s17.word e (by unfold Writable;decide) _
  have p19 := one (s:=z19) (k:=19) (s19.code e) (by decide) pc19 h.live (dec19 e)
    (op19_eq _ _)
  let z20 := op19 z19
  have pc20 : z20.pc = offset base (4*20) := stepPC (v:=z19) (i:=19) pc19 rfl
  have p20 := one (s:=z20) (k:=20) (s19.code e) (by decide) pc20 h.live (dec20 e)
    (op20_eq _ _)
  let z21 := op20 z20
  have pc21 : z21.pc = offset base (4*21) := stepPC (v:=z20) (i:=20) pc20 rfl
  have p21 := one (s:=z21) (k:=21) (s19.code e) (by decide) pc21 h.live (dec21 e)
    (op21_eq _ _)
  have test : ConditionHolds .NE z21.pstate = false := by
    change (!((reg z20 2 &&& 7) == 0)) = false
    have testReg : reg z20 2 = dest s true ||| host s := by
      have left : reg z20 2 = (t.sp+160) ||| (reg t 20+320) := by rfl
      rw [left,h.sp,h.bp];rfl
    rw [testReg,alignedPair e true];rfl
  let z22 := {z21 with pc := z21.pc+4}
  rw [show op21 z21 = z22 by simp [op21,test,z22]] at p21
  have pc22 : z22.pc = offset base (4*22) := stepPC (v:=z21) (i:=21) pc21 rfl
  have p22 := one (s:=z22) (k:=22) (s19.code e) (by decide) pc22 h.live (dec22 e)
    (op22_eq _ _)
  let z23 := op22 z22
  have pc23 : z23.pc = offset base (4*23) := stepPC (v:=z22) (i:=22) pc22 rfl
  have p23 := one (s:=z23) (k:=23) (s19.code e) (by decide) pc23 h.live (dec23 e)
    (op23_eq _ _)
  let z24 := op23 z23
  have log := p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23))))))))))
  simp only [observe,sp16,sp18] at log
  have mem : z24.mem = (t.mem.write64 (loc s 304) (BitVec.ofNat 64 (size s))).write64
      (loc s 312) (reg z18 2) := by
    change z19.mem = _
    rw [m19,show z18.mem = z17.mem from rfl,m17,show reg z16 2 = reg t 21 from rfl,h.count]
    rfl
  refine ⟨z24,log,?_,h.live,h.sp,h.bp,h.count,h.mode,?_,?_,?_,?_,?_,s19,?_⟩
  · change z23.pc+(-10588) = _
    rw [pc23,offset,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change reg t 20+320 = _
    rw [h.bp];rfl
  · change t.sp+160 = _
    rw [h.sp];rfl
  · change t.sp+304 = _
    rw [h.sp];rfl
  · rw [mem,otherWord e (by decide) (by decide) (by decide),word_roundtrip]
  · change z23.pc+4 = _
    rw [pc23,offset,BitVec.add_assoc];rfl
  · rw [mem]
    exact (h.header.write e (by decide) (by decide) _).write e (by decide) (by decide) _

def logLong (base : Address) (s : State) : List Event :=
  [⟨base+192,4,[]⟩,⟨base+196,4,[]⟩,⟨base+200,4,[]⟩,⟨base+204,4,[(.write,loc s 304,8)]⟩,⟨base+208,4,[]⟩,⟨base+212,4,[(.write,loc s 312,8)]⟩,⟨base+216,4,[]⟩,⟨base+220,4,[]⟩,⟨base+224,4,[]⟩,⟨base+228,4,[]⟩,⟨base+232,4,[]⟩]

theorem callLong (e : Entry base delta s) (h : Ready base s t false) :
    ∃ u, Path base delta t (logLong base s) u ∧ CopyStart base s u false := by
  have pc48 : t.pc = offset base (4*48) := h.pc
  have s48 := h.stable
  have p48 := one (s:=t) (k:=48) (s48.code e) (by decide) pc48 h.live (dec48 e)
    (op48_eq _ _)
  let z49 := op48 t
  have pc49 : z49.pc = offset base (4*49) := stepPC (v:=t) (i:=48) pc48 rfl
  have p49 := one (s:=z49) (k:=49) (s48.code e) (by decide) pc49 h.live (dec49 e)
    (op49_eq _ _)
  let z50 := op49 z49
  have pc50 : z50.pc = offset base (4*50) := stepPC (v:=z49) (i:=49) pc49 rfl
  have p50 := one (s:=z50) (k:=50) (s48.code e) (by decide) pc50 h.live (dec50 e)
    (op50_eq _ _)
  let z51 := op50 z50
  have pc51 : z51.pc = offset base (4*51) := stepPC (v:=z50) (i:=50) pc50 rfl
  have sp51 : z51.sp = buf s := h.sp
  have p51 := one (s:=z51) (k:=51) (s48.code e) (by decide) pc51 h.live (dec51 e)
    (op51_eq _ _ (bufAlign e sp51) (by rw [sp51];exact s48.grant e (i:=304) (by decide)))
  let z52 := op51 z51
  have pc52 : z52.pc = offset base (4*52) := stepPC (v:=z51) (i:=51) pc51 rfl
  have m52 : z52.mem = z51.mem.write64 (loc s 304) (reg z51 2) := by
    change z51.mem.write64 (z51.sp+304) _ = _
    rw [sp51];rfl
  have s52 : Stable s z52.mem := by
    rw [m52];exact s48.word e (by unfold Writable;decide) _
  have p52 := one (s:=z52) (k:=52) (s52.code e) (by decide) pc52 h.live (dec52 e)
    (op52_eq _ _)
  let z53 := op52 z52
  have pc53 : z53.pc = offset base (4*53) := stepPC (v:=z52) (i:=52) pc52 rfl
  have sp53 : z53.sp = buf s := h.sp
  have p53 := one (s:=z53) (k:=53) (s52.code e) (by decide) pc53 h.live (dec53 e)
    (op53_eq _ _ (bufAlign e sp53) (by rw [sp53];exact s52.grant e (i:=312) (by decide)))
  let z54 := op53 z53
  have pc54 : z54.pc = offset base (4*54) := stepPC (v:=z53) (i:=53) pc53 rfl
  have m54 : z54.mem = z53.mem.write64 (loc s 312) (reg z53 2) := by
    change z53.mem.write64 (z53.sp+312) _ = _
    rw [sp53];rfl
  have s54 : Stable s z54.mem := by
    rw [m54];exact s52.word e (by unfold Writable;decide) _
  have p54 := one (s:=z54) (k:=54) (s54.code e) (by decide) pc54 h.live (dec54 e)
    (op54_eq _ _)
  let z55 := op54 z54
  have pc55 : z55.pc = offset base (4*55) := stepPC (v:=z54) (i:=54) pc54 rfl
  have p55 := one (s:=z55) (k:=55) (s54.code e) (by decide) pc55 h.live (dec55 e)
    (op55_eq _ _)
  let z56 := op55 z55
  have pc56 : z56.pc = offset base (4*56) := stepPC (v:=z55) (i:=55) pc55 rfl
  have p56 := one (s:=z56) (k:=56) (s54.code e) (by decide) pc56 h.live (dec56 e)
    (op56_eq _ _)
  have test : ConditionHolds .NE z56.pstate = false := by
    change (!((reg z55 2 &&& 7) == 0)) = false
    have testReg : reg z55 2 = dest s false ||| host s := by
      have left : reg z55 2 = (t.sp+24) ||| (reg t 20+320) := by rfl
      rw [left,h.sp,h.bp];rfl
    rw [testReg,alignedPair e false];rfl
  let z57 := {z56 with pc := z56.pc+4}
  rw [show op56 z56 = z57 by simp [op56,test,z57]] at p56
  have pc57 : z57.pc = offset base (4*57) := stepPC (v:=z56) (i:=56) pc56 rfl
  have p57 := one (s:=z57) (k:=57) (s54.code e) (by decide) pc57 h.live (dec57 e)
    (op57_eq _ _)
  let z58 := op57 z57
  have pc58 : z58.pc = offset base (4*58) := stepPC (v:=z57) (i:=57) pc57 rfl
  have p58 := one (s:=z58) (k:=58) (s54.code e) (by decide) pc58 h.live (dec58 e)
    (op58_eq _ _)
  let z59 := op58 z58
  have log := p48.trans (p49.trans (p50.trans (p51.trans (p52.trans (p53.trans (p54.trans (p55.trans (p56.trans (p57.trans (p58))))))))))
  simp only [observe,sp51,sp53] at log
  have mem : z59.mem = (t.mem.write64 (loc s 304) (BitVec.ofNat 64 (size s))).write64
      (loc s 312) (reg z53 2) := by
    change z54.mem = _
    rw [m54,show z53.mem = z52.mem from rfl,m52,show reg z51 2 = reg t 21 from rfl,h.count]
    rfl
  refine ⟨z59,log,?_,h.live,h.sp,h.bp,h.count,h.mode,?_,?_,?_,?_,?_,s54,?_⟩
  · change z58.pc+(-10728) = _
    rw [pc58,offset,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change reg t 20+320 = _
    rw [h.bp];rfl
  · change t.sp+24 = _
    rw [h.sp];rfl
  · change t.sp+304 = _
    rw [h.sp];rfl
  · rw [mem,otherWord e (by decide) (by decide) (by decide),word_roundtrip]
  · change z58.pc+4 = _
    rw [pc58,offset,BitVec.add_assoc];rfl
  · rw [mem]
    exact (h.header.write e (by decide) (by decide) _).write e (by decide) (by decide) _

end Quic.PeerIDOk.ARM64
