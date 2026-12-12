import Proofs.QuicCryptoUnackedX86Result

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def entryTrace (k : Public) : List Access :=
  [writeAt k.entry 0 1 (k.stack - 8), readAt k.entry 1 3 k.layout.request,
    idle k.entry 2 3, readAt k.entry 3 4 (address k.layout.request 8),
    idle k.entry 4 7, readAt k.entry 5 8 k.layout.sent,
    readAt k.entry 6 7 (address k.layout.conn countOffset), idle k.entry 7 3, idle k.entry 8 2]

def bodyTrace (k : Public) : List Access :=
  if k.layout.count = 0 then [] else
    ringTrace k.entry k.layout ++ recordsTrace k.entry k.layout 0 k.records

def entireTrace (k : Public) : List Access :=
  entryTrace k ++ bodyTrace k ++ finishTrace k

def pushed (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.rsp - 8)}

theorem entrySetup {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Walk l.actualEntry (returnPC l) (entryTrace (key (os := os) l s)) s.machine t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry (if s.layout.count = 0 then 40 else 9) ∧
      t.mem = savedMemory s.machine ∧ t.regs.rax = s.layout.conn ∧ t.regs.rdi = s.layout.state ∧
      t.regs.r8 = s.layout.space.toBitVec.setWidth 64 ∧ t.regs.r9 = s.sent.toBitVec ∧
      t.regs.r10 = .ofNat 64 s.layout.count ∧ controlled (pushed s.machine) t := by
  obtain ⟨a, wa, ra, pa, regs, mem, df, oracle, ambient⟩ := parseRequest h
  have conn : a.regs.rax = s.layout.conn := by rw [regs]; rfl
  have area : a.regs.r8 = s.layout.space.toBitVec.setWidth 64 := by rw [regs]; rfl
  have state : a.regs.rdi = s.layout.state := by rw [regs]; exact h.argState
  obtain ⟨t, wt, rt, pt, mt, c, area', best, n, d, ft⟩ := setupBody h ra pa mem conn area
  have ca : controlled (pushed s.machine) a := by
    refine ⟨?_, ?_, ?_, df, congrArg Oracle.bits oracle, ?_⟩
    · rw [regs]; rfl
    · rw [regs]; rfl
    · intro r x y z w v u q p b
      rw [regs]
      cases r <;> first | contradiction | rfl
    · have eq := congrArg (fun m : Cpu => {m with regs := (pushed s.machine).regs}) ambient
      simpa [pushed, oracle] using eq
  refine ⟨t, ?_, rt, pt, mt.trans mem, c, d.trans state, area', best, n, controlledTrans ca ft⟩
  simpa [entryTrace, key, publicKey] using wa.append wt

theorem scanBody {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (pc : a.rip = site l.actualEntry (if s.layout.count = 0 then 40 else 9))
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (state : a.regs.rdi = s.layout.state)
    (space : a.regs.r8 = s.layout.space.toBitVec.setWidth 64)
    (sent : a.regs.r9 = s.sent.toBitVec) (count : a.regs.r10 = .ofNat 64 s.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) (bodyTrace (key (os := os) l s)) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 40 ∧ t.mem = a.mem ∧
      t.regs.r9 = (expected s.layout s.sent s.slots).toBitVec ∧ controlled a t := by
  let k := key (os := os) l s
  let b := s.layout
  let all := occupied b.head b.count b.capacity s.slots
  have len : all.length = b.count := occupied_length ..
  have val : expected b s.sent s.slots = all.foldl (recordMin b.space) s.sent := rfl
  by_cases empty : b.count = 0
  · have zero : s.layout.count = 0 := empty
    have allnil : all = [] := by
      apply List.eq_nil_of_length_eq_zero
      exact len.trans zero
    have value : a.regs.r9 = (expected b s.sent s.slots).toBitVec := by
      rw [val, allnil]; exact sent
    refine ⟨a, ?_, ready, by simpa [zero] using pc, rfl, value, controlledRefl _⟩
    simp [bodyTrace, key, publicKey, zero, Walk.nil]
  · have nonzero : s.layout.count ≠ 0 := empty
    have at9 : a.rip = site l.actualEntry 9 := by simpa [nonzero] using pc
    obtain ⟨m, wm, rm, pm, mm, ptr, last, cur, sp, best, n, fm⟩ :=
      ringStart h ready at9 mem conn state (Nat.pos_of_ne_zero nonzero)
    have n' : m.regs.r10 = .ofNat 64 all.length := by rw [len]; exact n.trans count
    have at17 : m.rip = site l.actualEntry (if all.isEmpty then 40 else 17) := by
      cases casesAll : all <;> simp_all
    have regs : RingRegs m b 0 all.length s.sent := ⟨sp.trans space, best.trans sent, n', ptr, last, cur⟩
    obtain ⟨t, wt, rt, pt, mt, tv, ft⟩ :=
      scanRecords h all (Nat.zero_le _) List.drop_zero rm at17 (mm.trans mem) regs
    refine ⟨t, ?_, rt, pt, mt.trans mm, ?_, controlledTrans fm ft⟩
    · simpa [bodyTrace, key, publicKey, nonzero, all, b] using wm.append wt
    · rw [val]; exact tv

theorem preserveWithPop {a b t : Cpu} (ac : controlled (pushed a) b)
    (rbx : t.regs.rbx = a.regs.rbx)
    (regs : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .rax → t.regs.get r = b.regs.get r)
    (df : t.flags.df = b.flags.df) (bits : t.oracle.bits = b.oracle.bits)
    (ambient : {t with regs := b.regs, rip := b.rip, flags := b.flags, oracle := b.oracle, mem := b.mem} = b) :
    preserved a t := by
  obtain ⟨_, _, kept, d, o, f⟩ := ac
  refine ⟨?_, df.trans d, bits.trans o, ?_⟩
  · intro r ar cx dx si di eight nine ten eleven sp
    by_cases br : r = .rbx
    · subst r
      exact rbx
    · rw [regs r sp br ar, kept r ar cx si di eight nine ten eleven br]
      cases r <;> first | contradiction | rfl
  · let strip (m : Cpu) : Cpu :=
      {m with regs := a.regs, rip := a.rip, flags := a.flags, oracle := a.oracle, mem := a.mem}
    have c1 : strip t = strip b := by simpa only [strip] using congrArg strip ambient
    have c2 : strip b = strip (pushed a) := by simpa only [strip] using congrArg strip f
    exact c1.trans (c2.trans rfl)

theorem replay {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry (returnPC l) (entireTrace (key (os := os) l s)) s.machine t ∧
      t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.machine.regs.rsp + 8 ∧
      preserved s.machine t ∧
      t.mem = (savedMemory s.machine).writeSize .q s.layout.result (expected s.layout s.sent s.slots).toBitVec := by
  obtain ⟨a, wa, ra, pa, ma, ca, sa, space, best, count, fa⟩ := entrySetup h
  obtain ⟨b, wb, rb, pb, mb, bv, fb⟩ := scanBody h ra pa ma ca sa space best count
  have f := controlledTrans fa fb
  have arg : b.regs.rdx = s.layout.result := f.2.1.trans h.argResult
  have sp : b.regs.rsp = s.machine.regs.rsp - 8 := f.1
  obtain ⟨t, wt, pt, alive, status, rsp, rbx, regs, df, bits, frame, mem⟩ :=
    publish h rb pb (mb.trans ma) arg sp bv
  exact ⟨t, (wa.append wb |>.append wt).execute pt, pt, alive, status, rsp,
    preserveWithPop f rbx regs df bits frame, mem⟩

end Quic.CryptoUnacked.X86_64
