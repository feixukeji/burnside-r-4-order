// Candidate construction only. The final checker does not use these rows.
enum Mode { cycle, swapFirst, invertFirst, multiplyFirst, star };
constexpr array<Mode,5> modes{cycle,swapFirst,invertFirst,multiplyFirst,star};

Indices update(const Table& table, const Indices& x, int c, Mode op) {
    auto right = [&](const Indices& v,int j) { return image(table.R[j],v); };
    auto left = [&](const Indices& v,int j) { return image(table.L[j],v); };
    if (op==star) {
        auto y=left(x,c);
        add(y,left(y,c));
        return y;
    }
    if (op==cycle) return right(x,(c+1)%d);
    if (op==swapFirst) return right(x,c<2?1-c:c);
    auto y=right(x,c);
    if (c==0 && op==invertFirst) add(y,right(y,0));
    if (c==0 && op==multiplyFirst) {
        add(y,right(y,1));
        add(y,right(x,1));
    }
    return y;
}

bool forceClosure() { return getenv("B74_FORCE_CLOSURE")!=nullptr; }

void closeIdentities(Extension& extension, const Table& proper, const Indices& support) {
    const int offset=proper.size();
    const int width=extension.variables.size();
    if (width==0) return;
    const int old=extension.a.size();

    // The new full-support slots are formal border increments. Each is
    // its border word plus the previous reduction of that same word.
    Table provisional=proper;
    Indices provisionalSupport=support;
    extension.append(provisional,provisionalSupport,extension.mask);
    provisional.resizeMaps();
    require(provisional.size()==offset+width,"full-support increments");

    unordered_map<Word,int> index;
    for (int i=0; i<old; ++i) index.emplace(provisional.words[i],i);
    Indices prefix(provisional.size());
    for (int i=1; i<provisional.size(); ++i) {
        const auto& w=provisional.words[i];
        prefix[i]=index.at(w.substr(0,w.size()-1));
    }

    Quotient quotient(width);
    Indices pending;
    auto impose = [&](const Indices& residual) {
        if (residual.empty()) return;
        require(residual.front()>=offset,"identity residue outside new full support");
        Row row(blocks(width));
        for (int j:residual) flip(row,j-offset);
        int k=quotient.impose(row);
        if (k>=0) pending.push_back(k);
    };
    const auto& R=provisional.R[0];
    const auto& L=provisional.L[0];
    impose(image(R,image(R,R[0])));
    for (int k=0; k<old; ++k) {
        auto x=image(R,L[k]);
        auto residue=image(L,x);
        add(residue,image(R,x));
        impose(residue);
    }
    cout<<"closure degree "<<extension.t<<" support "<<d
        <<" slots "<<width<<" sandwich rank "<<pending.size()<<endl;

    array<Map,modes.size()> actions;
    for (auto op:modes) {
        Map P(provisional.size());
        P[0]={0};
        for (int k=1; k<provisional.size(); ++k) {
            const int c=provisional.words[k].back();
            P[k]=update(provisional,P[prefix[k]],c,op);
            if (k>=offset)
                add(P[k],image(P,extension.a.R[c][prefix[k]]));
        }
        for (int c=0; c<d; ++c) for (int k=0; k<old; ++k) {
            const auto& column=provisional.R[c][k];
            if (column.size()==1 && column[0]<offset &&
                prefix[column[0]]==k && !provisional.words[column[0]].empty() &&
                provisional.words[column[0]].back()==c) continue;
            auto residue=image(P,column);
            add(residue,update(provisional,P[k],c,op));
            impose(residue);
        }
        if (op==star) for (int k=0; k<old; ++k) {
            auto p=P[k];
            add(p,{k});
            auto xp=image(L,p);
            auto residue=image(L,xp);
            add(residue,image(R,xp));
            add(residue,image(R,image(R,p)));
            impose(residue);
        }
        actions[op].reserve(width);
        for (int k=offset; k<provisional.size(); ++k)
            actions[op].push_back(move(P[k]));
        cout<<" closure operation "<<op<<" initial rank "<<pending.size()<<endl;
    }

    // Every new pivot represents a relation in the provisional algebra.
    // Reduce its images until the relation space is invariant.
    for (size_t j=0; j<pending.size(); ++j) {
        Indices row;
        visit(quotient.pivots[pending[j]],[&](int i) { row.push_back(i); });
        for (const auto& action:actions) impose(image(action,row));
    }
    cout<<" closure final rank "<<pending.size()
        <<" new full support "<<quotient.dimension<<endl;
    quotient.reduce(extension.tail,extension.variables);
    for (int k:extension.variables)
        require(int(extension.borders[k].word.size())==extension.t,
                "closure retained a shorter border");
}
