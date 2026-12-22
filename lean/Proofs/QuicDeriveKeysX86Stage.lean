import Proofs.QuicDeriveKeysX86Exit
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

theorem stage10 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+10) (live : t.ms = none) (df : t.flags.df = false)
    (stack : t.regs.rsp = s.regs.rsp-48) (arg0 : t.regs.rdi = s.regs.rdi) (arg1 : t.regs.rsi = s.regs.rsi) :
    ∃ u, Path base t [⟨base+10,4,[]⟩,⟨base+14,3,[]⟩,⟨base+17,3,[]⟩] u ∧
    u.rip = base+20 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi := by
  let v10 := t
  have pc10 : v10.rip = base+10 := loc
  have p10 := single10 (s:=v10) code pc10 live
  let v14 := op10 v10
  have pc14 : v14.rip = base+14 := by
    change v10.rip+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p14 := single14 (s:=v14) code pc14 live
  let v17 := op14 v14
  have pc17 : v17.rip = base+17 := by
    change v14.rip+3 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p17 := single17 (s:=v17) code pc17 live
  let v20 := op17 v17
  have pc20 : v20.rip = base+20 := by
    change v17.rip+3 = _
    rw [pc17,BitVec.add_assoc];rfl
  refine ⟨v20,p10.trans (p14.trans (p17)),pc20,rfl,live,df,
    ?_,arg0,arg1⟩
  change t.regs.rsp-40 = _
  rw [stack,BitVec.sub_sub];rfl

theorem stage20 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+20) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi) :
    ∃ u, Path base t [⟨base+20,3,[]⟩,⟨base+23,7,[]⟩,⟨base+30,5,[]⟩] u ∧
    u.rip = base+35 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4230 ∧
    u.regs.rdx = 8 := by
  let v20 := t
  have pc20 : v20.rip = base+20 := loc
  have p20 := single20 (s:=v20) code pc20 live
  let v23 := op20 v20
  have pc23 : v23.rip = base+23 := by
    change v20.rip+3 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=v23) code pc23 live
  let v30 := op23 v23
  have pc30 : v30.rip = base+30 := by
    change v23.rip+7 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p30 := single30 (s:=v30) code pc30 live
  let v35 := op30 v30
  have pc35 : v35.rip = base+35 := by
    change v30.rip+5 = _
    rw [pc30,BitVec.add_assoc];rfl
  refine ⟨v35,p20.trans (p23.trans (p30)),pc35,rfl,live,df,
    rsp,rbx,rbp,rbx,?_,rfl⟩
  change v23.rip+7+4200 = _
  rw [pc23,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem stage35 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+35) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4230)
    (rdx : t.regs.rdx = 8) :
    ∃ u, Path base t [⟨base+35,2,[]⟩,⟨base+37,3,[]⟩] u ∧
    u.rip = base+40 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4230 ∧
    u.regs.rdx = 8 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 := by
  let v35 := t
  have pc35 : v35.rip = base+35 := loc
  have p35 := single35 (s:=v35) code pc35 live
  let v37 := op35 v35
  have pc37 : v37.rip = base+37 := by
    change v35.rip+2 = _
    rw [pc35,BitVec.add_assoc];rfl
  have p37 := single37 (s:=v37) code pc37 live
  let v40 := op37 v37
  have pc40 : v40.rip = base+40 := by
    change v37.rip+3 = _
    rw [pc37,BitVec.add_assoc];rfl
  refine ⟨v40,p35.trans (p37),pc40,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rfl,rfl⟩

theorem stage40 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+40) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4230)
    (rdx : t.regs.rdx = 8)
    (rcx : t.regs.rcx = 0)
    (r8 : t.regs.r8 = 0) :
    ∃ u, Path base t [⟨base+40,6,[]⟩,⟨base+46,4,[]⟩] u ∧
    u.rip = base+50 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4230 ∧
    u.regs.rdx = 8 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 ∧
    u.regs.r9 = 16 ∧
    u.regs.r10 = s.regs.rsi+0 := by
  let v40 := t
  have pc40 : v40.rip = base+40 := loc
  have p40 := single40 (s:=v40) code pc40 live
  let v46 := op40 v40
  have pc46 : v46.rip = base+46 := by
    change v40.rip+6 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p46 := single46 (s:=v46) code pc46 live
  let v50 := op46 v46
  have pc50 : v50.rip = base+50 := by
    change v46.rip+4 = _
    rw [pc46,BitVec.add_assoc];rfl
  refine ⟨v50,p40.trans (p46),pc50,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rcx,r8,rfl,?_⟩
  change t.regs.rbp+0 = _
  rw [rbp]

theorem stage55 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+55) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi) :
    ∃ u, Path base t [⟨base+55,3,[]⟩,⟨base+58,7,[]⟩,⟨base+65,5,[]⟩] u ∧
    u.rip = base+70 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4238 ∧
    u.regs.rdx = 7 := by
  let v55 := t
  have pc55 : v55.rip = base+55 := loc
  have p55 := single55 (s:=v55) code pc55 live
  let v58 := op55 v55
  have pc58 : v58.rip = base+58 := by
    change v55.rip+3 = _
    rw [pc55,BitVec.add_assoc];rfl
  have p58 := single58 (s:=v58) code pc58 live
  let v65 := op58 v58
  have pc65 : v65.rip = base+65 := by
    change v58.rip+7 = _
    rw [pc58,BitVec.add_assoc];rfl
  have p65 := single65 (s:=v65) code pc65 live
  let v70 := op65 v65
  have pc70 : v70.rip = base+70 := by
    change v65.rip+5 = _
    rw [pc65,BitVec.add_assoc];rfl
  refine ⟨v70,p55.trans (p58.trans (p65)),pc70,rfl,live,df,
    rsp,rbx,rbp,rbx,?_,rfl⟩
  change v58.rip+7+4173 = _
  rw [pc58,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem stage70 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+70) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4238)
    (rdx : t.regs.rdx = 7) :
    ∃ u, Path base t [⟨base+70,2,[]⟩,⟨base+72,3,[]⟩] u ∧
    u.rip = base+75 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4238 ∧
    u.regs.rdx = 7 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 := by
  let v70 := t
  have pc70 : v70.rip = base+70 := loc
  have p70 := single70 (s:=v70) code pc70 live
  let v72 := op70 v70
  have pc72 : v72.rip = base+72 := by
    change v70.rip+2 = _
    rw [pc70,BitVec.add_assoc];rfl
  have p72 := single72 (s:=v72) code pc72 live
  let v75 := op72 v72
  have pc75 : v75.rip = base+75 := by
    change v72.rip+3 = _
    rw [pc72,BitVec.add_assoc];rfl
  refine ⟨v75,p70.trans (p72),pc75,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rfl,rfl⟩

theorem stage75 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+75) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4238)
    (rdx : t.regs.rdx = 7)
    (rcx : t.regs.rcx = 0)
    (r8 : t.regs.r8 = 0) :
    ∃ u, Path base t [⟨base+75,6,[]⟩,⟨base+81,4,[]⟩] u ∧
    u.rip = base+85 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4238 ∧
    u.regs.rdx = 7 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 ∧
    u.regs.r9 = 12 ∧
    u.regs.r10 = s.regs.rsi+16 := by
  let v75 := t
  have pc75 : v75.rip = base+75 := loc
  have p75 := single75 (s:=v75) code pc75 live
  let v81 := op75 v75
  have pc81 : v81.rip = base+81 := by
    change v75.rip+6 = _
    rw [pc75,BitVec.add_assoc];rfl
  have p81 := single81 (s:=v81) code pc81 live
  let v85 := op81 v81
  have pc85 : v85.rip = base+85 := by
    change v81.rip+4 = _
    rw [pc81,BitVec.add_assoc];rfl
  refine ⟨v85,p75.trans (p81),pc85,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rcx,r8,rfl,?_⟩
  change t.regs.rbp+16 = _
  rw [rbp]

theorem stage97 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+97) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi) :
    ∃ u, Path base t [⟨base+97,3,[]⟩,⟨base+100,7,[]⟩,⟨base+107,5,[]⟩] u ∧
    u.rip = base+112 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4245 ∧
    u.regs.rdx = 7 := by
  let v97 := t
  have pc97 : v97.rip = base+97 := loc
  have p97 := single97 (s:=v97) code pc97 live
  let v100 := op97 v97
  have pc100 : v100.rip = base+100 := by
    change v97.rip+3 = _
    rw [pc97,BitVec.add_assoc];rfl
  have p100 := single100 (s:=v100) code pc100 live
  let v107 := op100 v100
  have pc107 : v107.rip = base+107 := by
    change v100.rip+7 = _
    rw [pc100,BitVec.add_assoc];rfl
  have p107 := single107 (s:=v107) code pc107 live
  let v112 := op107 v107
  have pc112 : v112.rip = base+112 := by
    change v107.rip+5 = _
    rw [pc107,BitVec.add_assoc];rfl
  refine ⟨v112,p97.trans (p100.trans (p107)),pc112,rfl,live,df,
    rsp,rbx,rbp,rbx,?_,rfl⟩
  change v100.rip+7+4138 = _
  rw [pc100,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem stage112 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+112) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4245)
    (rdx : t.regs.rdx = 7) :
    ∃ u, Path base t [⟨base+112,2,[]⟩,⟨base+114,3,[]⟩] u ∧
    u.rip = base+117 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4245 ∧
    u.regs.rdx = 7 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 := by
  let v112 := t
  have pc112 : v112.rip = base+112 := loc
  have p112 := single112 (s:=v112) code pc112 live
  let v114 := op112 v112
  have pc114 : v114.rip = base+114 := by
    change v112.rip+2 = _
    rw [pc112,BitVec.add_assoc];rfl
  have p114 := single114 (s:=v114) code pc114 live
  let v117 := op114 v114
  have pc117 : v117.rip = base+117 := by
    change v114.rip+3 = _
    rw [pc114,BitVec.add_assoc];rfl
  refine ⟨v117,p112.trans (p114),pc117,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rfl,rfl⟩

theorem stage117 (s : Cpu) (code : readsImage t.mem.read base x86Image)
    (loc : t.rip = base+117) (live : t.ms = none) (df : t.flags.df = false)
    (rsp : t.regs.rsp = s.regs.rsp-88)
    (rbx : t.regs.rbx = s.regs.rdi)
    (rbp : t.regs.rbp = s.regs.rsi)
    (rdi : t.regs.rdi = s.regs.rdi)
    (rsi : t.regs.rsi = base+4245)
    (rdx : t.regs.rdx = 7)
    (rcx : t.regs.rcx = 0)
    (r8 : t.regs.r8 = 0) :
    ∃ u, Path base t [⟨base+117,6,[]⟩,⟨base+123,4,[]⟩] u ∧
    u.rip = base+127 ∧ u.mem = t.mem ∧ u.ms = none ∧ u.flags.df = false ∧
    u.regs.rsp = s.regs.rsp-88 ∧
    u.regs.rbx = s.regs.rdi ∧
    u.regs.rbp = s.regs.rsi ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = base+4245 ∧
    u.regs.rdx = 7 ∧
    u.regs.rcx = 0 ∧
    u.regs.r8 = 0 ∧
    u.regs.r9 = 16 ∧
    u.regs.r10 = s.regs.rsi+32 := by
  let v117 := t
  have pc117 : v117.rip = base+117 := loc
  have p117 := single117 (s:=v117) code pc117 live
  let v123 := op117 v117
  have pc123 : v123.rip = base+123 := by
    change v117.rip+6 = _
    rw [pc117,BitVec.add_assoc];rfl
  have p123 := single123 (s:=v123) code pc123 live
  let v127 := op123 v123
  have pc127 : v127.rip = base+127 := by
    change v123.rip+4 = _
    rw [pc123,BitVec.add_assoc];rfl
  refine ⟨v127,p117.trans (p123),pc127,rfl,live,df,
    rsp,rbx,rbp,rdi,rsi,rdx,rcx,r8,rfl,?_⟩
  change t.regs.rbp+32 = _
  rw [rbp]

end Quic.DeriveKeys.X86_64
