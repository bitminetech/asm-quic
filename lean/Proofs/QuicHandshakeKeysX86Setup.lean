import Proofs.QuicHandshakeKeysX86InstallCall
import Proofs.QuicHandshakeKeysX86ExpandCall
import Proofs.QuicHandshakeKeysX86ExtractCall
namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

theorem Resident.move (r : Resident base s t) (mem : u.mem = t.mem)
    (live : u.ms = t.ms) (df : u.flags.df = t.flags.df) (owner : u.regs.rbx = t.regs.rbx)
    (block : tls u = tls t) : Resident base s u := by
  refine ⟨live.trans r.live,df.trans r.df,?_,owner.trans r.owner,block.trans r.block,?_⟩
  · unfold saved
    rw [mem]
    exact r.stack
  · rw [mem]
    exact r.frame

theorem exactCall (w : Cpu) (displacement dst ret slot : Val) (live : w.ms = none)
    (ok : canonical dst = true) (target : w.rip+5#64+displacement = dst)
    (link : w.rip+5#64 = ret) (push : w.regs.rsp-8 = slot) :
    step ⟨.call (.rel displacement),5⟩ w =
      {w with regs := {w.regs with rsp := slot},rip := dst,mem := w.mem.writeSize .q slot ret} := by
  rw [call_effect w displacement live (by rw [target];exact ok),target,link]
  change {w with regs := {w.regs with rsp := w.regs.rsp - 8},rip := dst,mem := w.mem.writeSize .q (w.regs.rsp - 8) ret} = _
  rw [push]

def startLog (base sp : Val) := saveLog base sp 6 ++ [⟨base+10,4,[]⟩]

theorem initial (e : Entry base s) :
    ∃ t, Path base s (startLog base s.regs.rsp) t ∧ Resumed base s t 14 ∧
      Stable (bottom s) 1728 s.mem.read t.mem.read := by
  have r := start e
  have code := r.image e
  let a := afterPush .currentUnix s 6
  have pc : a.rip = base+10 := by
    change s.rip+10 = _
    rw [e.pc]
  have path := single10 (s:=a) code pc r.live
  let b := op10 a
  refine ⟨b,(savePath e 6 (by decide)).trans path,
    ⟨⟨r.live,r.df,r.stack,r.owner,r.block,r.frame⟩,?_,?_⟩,?_⟩
  · change a.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · change s.regs.rsp-48-40 = _
    rw [BitVec.sub_sub];rfl
  · intro x f
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at f
    rw [bottomNat e] at f
    unfold outside
    omega

theorem setup14 (e : Entry base s) (r : Resumed base s t 14) :
    ∃ u, Path base t [⟨base+14,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 21 ∧
      u.regs.rdi = base+18352 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+14 := atPC
  refine ⟨op14 t,single14 (h.image e) pc h.live,rfl,⟨h.move (u:=op14 t) rfl rfl rfl rfl rfl,?_,sp⟩,by change t.rip+7+18331 = _;rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl⟩
  change t.rip+7 = base+21
  rw [pc,BitVec.add_assoc];rfl

theorem setup21 (e : Entry base s) (r : Resumed base s t 21) :
    ∃ u, Path base t [⟨base+21,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 25 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = tls s+56 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+21 := atPC
  refine ⟨op21 t,single21 (h.image e) pc h.live,rfl,⟨h.move (u:=op21 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,by change tls t+56 = _;rw [h.block]⟩
  change t.rip+4 = base+25
  rw [pc,BitVec.add_assoc];rfl

theorem setup25 (e : Entry base s) (r : Resumed base s t 25) :
    ∃ u, Path base t [⟨base+25,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 29 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = tls s+88 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+25 := atPC
  refine ⟨op25 t,single25 (h.image e) pc h.live,rfl,⟨h.move (u:=op25 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,by change tls t+88 = _;rw [h.block]⟩
  change t.rip+4 = base+29
  rw [pc,BitVec.add_assoc];rfl

def beginLog (base sp : Val) : List Event :=
  [⟨base+14,7,[]⟩,⟨base+21,4,[]⟩,⟨base+25,4,[]⟩,⟨base+29,5,[(.write,sp-88-8,8)]⟩]

theorem beginEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+29)
    (args : Quic.HkdfExtract.X86_64.pointers t = extractArgs false (pointers base s)) :
    ∃ u, Path base t [⟨base+29,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExtract base s u false 34 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := extractPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+34)}
  have call : step ⟨.call (.rel (-786)),5⟩ t = out := by
    have link : t.rip+5#64 = base+34 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-786) = extractPC base := by
      rw [link,extractPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-786) _ _ _ h.live e.extractValid target link push
  have edge := one (s:=t) (off:=29) code (by decide +kernel) atCall h.live dec29 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+34) e rfl,
    ⟨h.store (u:=out) e (base+34) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+34),by decide⟩,rfl,?_⟩
  exact args

theorem beginPath (e : Entry base s) (r : Resumed base s t 14) :
    ∃ u, Path base t (beginLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExtract base s u false 34 := by
  obtain ⟨v21,p14,m14,h21,e14rdi⟩ := setup14 e r
  obtain ⟨v25,p21,m21,h25,e21rdi,e21rsi⟩ := setup21 e h21
  obtain ⟨v29,p25,m25,h29,e25rdi,e25rsi,e25rdx⟩ := setup25 e h25
  have args : Quic.HkdfExtract.X86_64.pointers v29 = extractArgs false (pointers base s) := by
    change Quic.HkdfExtract.Inputs.mk v29.regs.rdi v29.regs.rsi v29.regs.rdx = _
    rw [e25rdi,e25rsi,e25rdx,e21rdi,e21rsi,e14rdi]
    simp only [extractArgs,HandshakeKeys.initial,finalArgs,pointers] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := beginEdge e h29.1 h29.2.2 h29.2.1 args
  rw [m25,m21,m14] at stable
  exact ⟨out,p14.trans (p21.trans (p25.trans (edge))),stable,ready⟩

theorem setup34 (e : Entry base s) (r : Resumed base s t 34) :
    ∃ u, Path base t [⟨base+34,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 38 ∧
      u.regs.rdi = tls s+88 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+34 := atPC
  refine ⟨op34 t,single34 (h.image e) pc h.live,rfl,⟨h.move (u:=op34 t) rfl rfl rfl rfl rfl,?_,sp⟩,by change tls t+88 = _;rw [h.block]⟩
  change t.rip+4 = base+38
  rw [pc,BitVec.add_assoc];rfl

theorem setup38 (e : Entry base s) (r : Resumed base s t 38) :
    ∃ u, Path base t [⟨base+38,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 45 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = base+18480 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+38 := atPC
  refine ⟨op38 t,single38 (h.image e) pc h.live,rfl,⟨h.move (u:=op38 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,by change t.rip+7+18435 = _;rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl⟩
  change t.rip+7 = base+45
  rw [pc,BitVec.add_assoc];rfl

theorem setup45 (e : Entry base s) (r : Resumed base s t 45) :
    ∃ u, Path base t [⟨base+45,5,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 50 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = 12 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+45 := atPC
  refine ⟨op45 t,single45 (h.image e) pc h.live,rfl,⟨h.move (u:=op45 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl⟩
  change t.rip+5 = base+50
  rw [pc,BitVec.add_assoc];rfl

theorem setup50 (e : Entry base s) (r : Resumed base s t 50) :
    ∃ u, Path base t [⟨base+50,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 54 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = tls s+120 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+50 := atPC
  refine ⟨op50 t,single50 (h.image e) pc h.live,rfl,⟨h.move (u:=op50 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,by change tls t+120 = _;rw [h.block]⟩
  change t.rip+4 = base+54
  rw [pc,BitVec.add_assoc];rfl

def clientLog (base sp : Val) : List Event :=
  [⟨base+34,4,[]⟩,⟨base+38,7,[]⟩,⟨base+45,5,[]⟩,⟨base+50,4,[]⟩,⟨base+54,5,[(.write,sp-88-8,8)]⟩]

theorem clientEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+54)
    (args : Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) .client) :
    ∃ u, Path base t [⟨base+54,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ Ready base s u .client 59 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := secretPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+59)}
  have call : step ⟨.call (.rel (-427)),5⟩ t = out := by
    have link : t.rip+5#64 = base+59 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-427) = secretPC base := by
      rw [link,secretPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-427) _ _ _ h.live e.secretValid target link push
  have edge := one (s:=t) (off:=54) code (by decide +kernel) atCall h.live dec54 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+59) e rfl,
    ⟨h.store (u:=out) e (base+59) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+59),by decide⟩,rfl,?_⟩
  exact args

theorem clientPath (e : Entry base s) (r : Resumed base s t 34) :
    ∃ u, Path base t (clientLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ Ready base s u .client 59 := by
  obtain ⟨v38,p34,m34,h38,e34rdi⟩ := setup34 e r
  obtain ⟨v45,p38,m38,h45,e38rdi,e38rsi⟩ := setup38 e h38
  obtain ⟨v50,p45,m45,h50,e45rdi,e45rsi,e45rdx⟩ := setup45 e h45
  obtain ⟨v54,p50,m50,h54,e50rdi,e50rsi,e50rdx,e50rcx⟩ := setup50 e h50
  have args : Quic.DeriveSecret.X86_64.pointers v54 = derive (pointers base s) .client := by
    change Quic.DeriveSecret.Args.mk (tls v54) v54.regs.rdi v54.regs.rsi v54.regs.rdx v54.regs.rcx = _
    rw [h54.1.block,e50rdi,e50rsi,e50rdx,e50rcx,e45rdi,e45rsi,e45rdx,e38rdi,e38rsi,e34rdi]
    simp only [derive,literal,Side.src,buffer,Side.slot,atByte,pointers,BitVec.add_assoc] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := clientEdge e h54.1 h54.2.2 h54.2.1 args
  rw [m50,m45,m38,m34] at stable
  exact ⟨out,p34.trans (p38.trans (p45.trans (p50.trans (edge)))),stable,ready⟩

theorem setup59 (e : Entry base s) (r : Resumed base s t 59) :
    ∃ u, Path base t [⟨base+59,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 63 ∧
      u.regs.rdi = tls s+88 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+59 := atPC
  refine ⟨op59 t,single59 (h.image e) pc h.live,rfl,⟨h.move (u:=op59 t) rfl rfl rfl rfl rfl,?_,sp⟩,by change tls t+88 = _;rw [h.block]⟩
  change t.rip+4 = base+63
  rw [pc,BitVec.add_assoc];rfl

theorem setup63 (e : Entry base s) (r : Resumed base s t 63) :
    ∃ u, Path base t [⟨base+63,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 70 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = base+18492 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+63 := atPC
  refine ⟨op63 t,single63 (h.image e) pc h.live,rfl,⟨h.move (u:=op63 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,by change t.rip+7+18422 = _;rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl⟩
  change t.rip+7 = base+70
  rw [pc,BitVec.add_assoc];rfl

theorem setup70 (e : Entry base s) (r : Resumed base s t 70) :
    ∃ u, Path base t [⟨base+70,5,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 75 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = 12 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+70 := atPC
  refine ⟨op70 t,single70 (h.image e) pc h.live,rfl,⟨h.move (u:=op70 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl⟩
  change t.rip+5 = base+75
  rw [pc,BitVec.add_assoc];rfl

theorem setup75 (e : Entry base s) (r : Resumed base s t 75) :
    ∃ u, Path base t [⟨base+75,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 82 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = tls s+152 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+75 := atPC
  refine ⟨op75 t,single75 (h.image e) pc h.live,rfl,⟨h.move (u:=op75 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,by change tls t+152 = _;rw [h.block]⟩
  change t.rip+7 = base+82
  rw [pc,BitVec.add_assoc];rfl

def serverLog (base sp : Val) : List Event :=
  [⟨base+59,4,[]⟩,⟨base+63,7,[]⟩,⟨base+70,5,[]⟩,⟨base+75,7,[]⟩,⟨base+82,5,[(.write,sp-88-8,8)]⟩]

theorem serverEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+82)
    (args : Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) .server) :
    ∃ u, Path base t [⟨base+82,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ Ready base s u .server 87 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := secretPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+87)}
  have call : step ⟨.call (.rel (-455)),5⟩ t = out := by
    have link : t.rip+5#64 = base+87 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-455) = secretPC base := by
      rw [link,secretPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-455) _ _ _ h.live e.secretValid target link push
  have edge := one (s:=t) (off:=82) code (by decide +kernel) atCall h.live dec82 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+87) e rfl,
    ⟨h.store (u:=out) e (base+87) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+87),by decide⟩,rfl,?_⟩
  exact args

theorem serverPath (e : Entry base s) (r : Resumed base s t 59) :
    ∃ u, Path base t (serverLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ Ready base s u .server 87 := by
  obtain ⟨v63,p59,m59,h63,e59rdi⟩ := setup59 e r
  obtain ⟨v70,p63,m63,h70,e63rdi,e63rsi⟩ := setup63 e h63
  obtain ⟨v75,p70,m70,h75,e70rdi,e70rsi,e70rdx⟩ := setup70 e h70
  obtain ⟨v82,p75,m75,h82,e75rdi,e75rsi,e75rdx,e75rcx⟩ := setup75 e h75
  have args : Quic.DeriveSecret.X86_64.pointers v82 = derive (pointers base s) .server := by
    change Quic.DeriveSecret.Args.mk (tls v82) v82.regs.rdi v82.regs.rsi v82.regs.rdx v82.regs.rcx = _
    rw [h82.1.block,e75rdi,e75rsi,e75rdx,e75rcx,e70rdi,e70rsi,e70rdx,e63rdi,e63rsi,e59rdi]
    simp only [derive,literal,Side.src,buffer,Side.slot,atByte,pointers,BitVec.add_assoc] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := serverEdge e h82.1 h82.2.2 h82.2.1 args
  rw [m75,m70,m63,m59] at stable
  exact ⟨out,p59.trans (p63.trans (p70.trans (p75.trans (edge)))),stable,ready⟩

theorem setup87 (e : Entry base s) (r : Resumed base s t 87) :
    ∃ u, Path base t [⟨base+87,5,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 92 ∧
      u.regs.rdi = 1 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+87 := atPC
  refine ⟨op87 t,single87 (h.image e) pc h.live,rfl,⟨h.move (u:=op87 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl⟩
  change t.rip+5 = base+92
  rw [pc,BitVec.add_assoc];rfl

theorem setup92 (e : Entry base s) (r : Resumed base s t 92) :
    ∃ u, Path base t [⟨base+92,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 96 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = tls s+120 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+92 := atPC
  refine ⟨op92 t,single92 (h.image e) pc h.live,rfl,⟨h.move (u:=op92 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,by change tls t+120 = _;rw [h.block]⟩
  change t.rip+4 = base+96
  rw [pc,BitVec.add_assoc];rfl

theorem setup96 (e : Entry base s) (r : Resumed base s t 96) :
    ∃ u, Path base t [⟨base+96,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 103 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = tls s+152 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+96 := atPC
  refine ⟨op96 t,single96 (h.image e) pc h.live,rfl,⟨h.move (u:=op96 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,by change tls t+152 = _;rw [h.block]⟩
  change t.rip+7 = base+103
  rw [pc,BitVec.add_assoc];rfl

def installLog (base sp : Val) : List Event :=
  [⟨base+87,5,[]⟩,⟨base+92,4,[]⟩,⟨base+96,7,[]⟩,⟨base+103,5,[(.write,sp-88-8,8)]⟩]

theorem installEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+103)
    (args : Quic.InstallKeys.X86_64.pointers (installPC base) t = pair (pointers base s)) :
    ∃ u, Path base t [⟨base+103,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyInstall base s u := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := installPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+108)}
  have call : step ⟨.call (.rel (212)),5⟩ t = out := by
    have link : t.rip+5#64 = base+108 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(212) = installPC base := by
      rw [link,installPC,BitVec.add_assoc];rfl
    exact exactCall t (212) _ _ _ h.live e.installValid target link push
  have edge := one (s:=t) (off:=103) code (by decide +kernel) atCall h.live dec103 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+108) e rfl,
    ⟨h.store (u:=out) e (base+108) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+108),by decide⟩,rfl,?_⟩
  exact args

theorem installPath (e : Entry base s) (r : Resumed base s t 87) :
    ∃ u, Path base t (installLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyInstall base s u := by
  obtain ⟨v92,p87,m87,h92,e87rdi⟩ := setup87 e r
  obtain ⟨v96,p92,m92,h96,e92rdi,e92rsi⟩ := setup92 e h92
  obtain ⟨v103,p96,m96,h103,e96rdi,e96rsi,e96rdx⟩ := setup96 e h96
  have args : Quic.InstallKeys.X86_64.pointers (installPC base) v103 = pair (pointers base s) := by
    change Quic.InstallKeys.Args.mk v103.regs.rbx v103.regs.rdi v103.regs.rsi v103.regs.rdx (Quic.InstallKeys.X86_64.childPC (installPC base)+4230) = _
    rw [h103.1.owner,e96rdi,e96rsi,e96rdx,e92rdi,e92rsi,e87rdi]
    simp only [pair,buffer,Side.slot,atByte,pointers] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := installEdge e h103.1 h103.2.2 h103.2.1 args
  rw [m96,m92,m87] at stable
  exact ⟨out,p87.trans (p92.trans (p96.trans (edge))),stable,ready⟩

theorem setup108 (e : Entry base s) (r : Resumed base s t 108) :
    ∃ u, Path base t [⟨base+108,4,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 112 ∧
      u.regs.rdi = tls s+88 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+108 := atPC
  refine ⟨op108 t,single108 (h.image e) pc h.live,rfl,⟨h.move (u:=op108 t) rfl rfl rfl rfl rfl,?_,sp⟩,by change tls t+88 = _;rw [h.block]⟩
  change t.rip+4 = base+112
  rw [pc,BitVec.add_assoc];rfl

theorem setup112 (e : Entry base s) (r : Resumed base s t 112) :
    ∃ u, Path base t [⟨base+112,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 119 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = base+18528 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+112 := atPC
  refine ⟨op112 t,single112 (h.image e) pc h.live,rfl,⟨h.move (u:=op112 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,by change t.rip+7+18409 = _;rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl⟩
  change t.rip+7 = base+119
  rw [pc,BitVec.add_assoc];rfl

theorem setup119 (e : Entry base s) (r : Resumed base s t 119) :
    ∃ u, Path base t [⟨base+119,5,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 124 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = 7 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+119 := atPC
  refine ⟨op119 t,single119 (h.image e) pc h.live,rfl,⟨h.move (u:=op119 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl⟩
  change t.rip+5 = base+124
  rw [pc,BitVec.add_assoc];rfl

set_option maxHeartbeats 4000000 in
theorem setup124 (e : Entry base s) (r : Resumed base s t 124) :
    ∃ u, Path base t [⟨base+124,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 131 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = base+18384 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+124 := atPC
  refine ⟨op124 t,single124 (h.image e) pc h.live,rfl,⟨h.move (u:=op124 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,by exact (congrArg (fun a : Val => a+7+18253) pc).trans (by rw [BitVec.add_assoc,BitVec.add_assoc];rfl)⟩
  change t.rip+7 = base+131
  rw [pc,BitVec.add_assoc];rfl

theorem setup131 (e : Entry base s) (r : Resumed base s t 131) :
    ∃ u, Path base t [⟨base+131,6,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 137 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = t.regs.rcx ∧ u.regs.r8 = 32 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+131 := atPC
  refine ⟨op131 t,single131 (h.image e) pc h.live,rfl,⟨h.move (u:=op131 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,rfl,rfl⟩
  change t.rip+6 = base+137
  rw [pc,BitVec.add_assoc];rfl

theorem setup137 (e : Entry base s) (r : Resumed base s t 137) :
    ∃ u, Path base t [⟨base+137,6,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 143 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = t.regs.rcx ∧ u.regs.r8 = t.regs.r8 ∧ u.regs.r9 = 32 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+137 := atPC
  refine ⟨op137 t,single137 (h.image e) pc h.live,rfl,⟨h.move (u:=op137 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change t.rip+6 = base+143
  rw [pc,BitVec.add_assoc];rfl

theorem setup143 (e : Entry base s) (r : Resumed base s t 143) :
    ∃ u, Path base t [⟨base+143,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 150 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = t.regs.rdx ∧ u.regs.rcx = t.regs.rcx ∧ u.regs.r8 = t.regs.r8 ∧ u.regs.r9 = t.regs.r9 ∧ u.regs.r10 = tls s+184 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+143 := atPC
  refine ⟨op143 t,single143 (h.image e) pc h.live,rfl,⟨h.move (u:=op143 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,rfl,rfl,rfl,rfl,by change tls t+184 = _;rw [h.block]⟩
  change t.rip+7 = base+150
  rw [pc,BitVec.add_assoc];rfl

def expandLog (base sp : Val) : List Event :=
  [⟨base+108,4,[]⟩,⟨base+112,7,[]⟩,⟨base+119,5,[]⟩,⟨base+124,7,[]⟩,⟨base+131,6,[]⟩,⟨base+137,6,[]⟩,⟨base+143,7,[]⟩,⟨base+150,5,[(.write,sp-88-8,8)]⟩]

theorem expandEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+150)
    (args : Quic.ExpandLabel.X86_64.pointers t = expandArgs (pointers base s)) :
    ∃ u, Path base t [⟨base+150,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExpand base s u 155 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := expandPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+155)}
  have call : step ⟨.call (.rel (-18363)),5⟩ t = out := by
    have link : t.rip+5#64 = base+155 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-18363) = expandPC base := by
      rw [link,expandPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-18363) _ _ _ h.live e.expandValid target link push
  have edge := one (s:=t) (off:=150) code (by decide +kernel) atCall h.live dec150 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+155) e rfl,
    ⟨h.store (u:=out) e (base+155) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+155),by decide⟩,rfl,?_⟩
  exact args

theorem expandPath (e : Entry base s) (r : Resumed base s t 108) :
    ∃ u, Path base t (expandLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExpand base s u 155 := by
  obtain ⟨v112,p108,m108,h112,e108rdi⟩ := setup108 e r
  obtain ⟨v119,p112,m112,h119,e112rdi,e112rsi⟩ := setup112 e h112
  obtain ⟨v124,p119,m119,h124,e119rdi,e119rsi,e119rdx⟩ := setup119 e h119
  obtain ⟨v131,p124,m124,h131,e124rdi,e124rsi,e124rdx,e124rcx⟩ := setup124 e h124
  obtain ⟨v137,p131,m131,h137,e131rdi,e131rsi,e131rdx,e131rcx,e131r8⟩ := setup131 e h131
  obtain ⟨v143,p137,m137,h143,e137rdi,e137rsi,e137rdx,e137rcx,e137r8,e137r9⟩ := setup137 e h137
  obtain ⟨v150,p143,m143,h150,e143rdi,e143rsi,e143rdx,e143rcx,e143r8,e143r9,e143r10⟩ := setup143 e h143
  have args : Quic.ExpandLabel.X86_64.pointers v150 = expandArgs (pointers base s) := by
    change Quic.ExpandLabel.Args.mk v150.regs.rdi v150.regs.rsi v150.regs.rdx v150.regs.rcx v150.regs.r8 v150.regs.r9 v150.regs.r10 = _
    rw [e143rdi,e143rsi,e143rdx,e143rcx,e143r8,e143r9,e143r10,e137rdi,e137rsi,e137rdx,e137rcx,e137r8,e137r9,e131rdi,e131rsi,e131rdx,e131rcx,e131r8,e124rdi,e124rsi,e124rdx,e124rcx,e119rdi,e119rsi,e119rdx,e112rdi,e112rsi,e108rdi]
    simp only [expandArgs,pointers,BitVec.add_assoc] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := expandEdge e h150.1 h150.2.2 h150.2.1 args
  rw [m143,m137,m131,m124,m119,m112,m108] at stable
  exact ⟨out,p108.trans (p112.trans (p119.trans (p124.trans (p131.trans (p137.trans (p143.trans (edge))))))),stable,ready⟩

theorem setup155 (e : Entry base s) (r : Resumed base s t 155) :
    ∃ u, Path base t [⟨base+155,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 162 ∧
      u.regs.rdi = tls s+184 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+155 := atPC
  refine ⟨op155 t,single155 (h.image e) pc h.live,rfl,⟨h.move (u:=op155 t) rfl rfl rfl rfl rfl,?_,sp⟩,by change tls t+184 = _;rw [h.block]⟩
  change t.rip+7 = base+162
  rw [pc,BitVec.add_assoc];rfl

theorem setup162 (e : Entry base s) (r : Resumed base s t 162) :
    ∃ u, Path base t [⟨base+162,2,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 164 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = 0 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+162 := atPC
  refine ⟨op162 t,single162 (h.image e) pc h.live,rfl,⟨h.move (u:=op162 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl⟩
  change t.rip+2 = base+164
  rw [pc,BitVec.add_assoc];rfl

theorem setup164 (e : Entry base s) (r : Resumed base s t 164) :
    ∃ u, Path base t [⟨base+164,7,[]⟩] u ∧ u.mem = t.mem ∧ Resumed base s u 171 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.rdx = tls s+184 := by
  obtain ⟨h,atPC,sp⟩ := r
  have pc : t.rip = base+164 := atPC
  refine ⟨op164 t,single164 (h.image e) pc h.live,rfl,⟨h.move (u:=op164 t) rfl rfl rfl rfl rfl,?_,sp⟩,rfl,rfl,by change tls t+184 = _;rw [h.block]⟩
  change t.rip+7 = base+171
  rw [pc,BitVec.add_assoc];rfl

def masterLog (base sp : Val) : List Event :=
  [⟨base+155,7,[]⟩,⟨base+162,2,[]⟩,⟨base+164,7,[]⟩,⟨base+171,5,[(.write,sp-88-8,8)]⟩]

theorem masterEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+171)
    (args : Quic.HkdfExtract.X86_64.pointers t = extractArgs true (pointers base s)) :
    ∃ u, Path base t [⟨base+171,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExtract base s u true 176 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := extractPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+176)}
  have call : step ⟨.call (.rel (-928)),5⟩ t = out := by
    have link : t.rip+5#64 = base+176 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-928) = extractPC base := by
      rw [link,extractPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-928) _ _ _ h.live e.extractValid target link push
  have edge := one (s:=t) (off:=171) code (by decide +kernel) atCall h.live dec171 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+176) e rfl,
    ⟨h.store (u:=out) e (base+176) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+176),by decide⟩,rfl,?_⟩
  exact args

theorem masterPath (e : Entry base s) (r : Resumed base s t 155) :
    ∃ u, Path base t (masterLog base s.regs.rsp) u ∧
      Stable (bottom s) 1728 t.mem.read u.mem.read ∧ ReadyExtract base s u true 176 := by
  obtain ⟨v162,p155,m155,h162,e155rdi⟩ := setup155 e r
  obtain ⟨v164,p162,m162,h164,e162rdi,e162rsi⟩ := setup162 e h162
  obtain ⟨v171,p164,m164,h171,e164rdi,e164rsi,e164rdx⟩ := setup164 e h164
  have args : Quic.HkdfExtract.X86_64.pointers v171 = extractArgs true (pointers base s) := by
    change Quic.HkdfExtract.Inputs.mk v171.regs.rdi v171.regs.rsi v171.regs.rdx = _
    rw [e164rdi,e164rsi,e164rdx,e162rdi,e162rsi,e155rdi]
    simp only [extractArgs,HandshakeKeys.initial,finalArgs,pointers] <;> rfl
  obtain ⟨out,edge,stable,ready⟩ := masterEdge e h171.1 h171.2.2 h171.2.1 args
  rw [m164,m162,m155] at stable
  exact ⟨out,p155.trans (p162.trans (p164.trans (edge))),stable,ready⟩

end Quic.HandshakeKeys.X86_64
